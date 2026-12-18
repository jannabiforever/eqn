#!/usr/bin/env python3
"""Measure how modular the workspace is and fail CI when it gets worse.

Run `scripts/check-modularity.py` to check, and
`scripts/check-modularity.py --update` after a change that removes a
dependency, to tighten `modularity/modules.json`. The rules and the measures
are explained in `modularity/README.md`.

Gates (any failure exits 1):
  layers        a normal dependency goes to the same or a higher layer, or a
                stable crate depends on an experimental one
  registration  a published crate is missing from the workspace dependencies,
                knope.toml or scripts/check-fresh-consumers.sh
  edges         a module depends on a module it did not depend on in
                modularity/modules.json (test code does not count)
  cycles        modules that were not in a dependency cycle now are

Reported only: non-test code lines and module count per crate.
"""
import collections
import json
import os
import pathlib
import re
import subprocess
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent
BASELINE = ROOT / "modularity" / "modules.json"


def strip_test_modules(src: str) -> str:
    """Drop every `#[cfg(test)] mod name { ... }` block, matching braces."""
    pattern = re.compile(r"#\[cfg\(test\)\]\s*(?:pub\s+)?mod\s+\w+\s*\{")
    out, i = [], 0
    while (m := pattern.search(src, i)) is not None:
        out.append(src[i : m.start()])
        depth, j = 1, m.end()
        while depth and j < len(src):
            depth += (src[j] == "{") - (src[j] == "}")
            j += 1
        i = j
    out.append(src[i:])
    return "".join(out)


def module_graph(crate_dir: pathlib.Path):
    """Edges `a -> b` between the top-level modules of a crate, from `crate::b`
    paths outside test code, plus non-test code lines per module."""
    src = crate_dir / "src"
    uses = collections.defaultdict(set)
    lines = collections.Counter()
    modules = set()
    for path in sorted(src.rglob("*.rs")):
        rel = path.relative_to(src)
        if "tests" in (p.removesuffix(".rs") for p in rel.parts):
            continue  # out-of-line `#[cfg(test)] mod tests;`
        top = rel.parts[0].removesuffix(".rs")
        text = re.sub(r"//[^\n]*", "", strip_test_modules(path.read_text()))
        if top != "lib":
            modules.add(top)
            lines[top] += sum(1 for line in text.splitlines() if line.strip())
        else:
            lines["<root>"] += sum(1 for line in text.splitlines() if line.strip())
            top = "<root>"
        for m in re.finditer(r"\bcrate::(\w+)", text):
            uses[top].add(m.group(1))
    edges = sorted(
        (a, b) for a, bs in uses.items() for b in bs if a != b and a in modules and b in modules
    )
    return sorted(modules), edges, sum(lines.values())


def cyclic_modules(modules, edges):
    """Modules that lie on a dependency cycle (members of a strongly connected
    component with more than one module), by Tarjan's algorithm."""
    adj = collections.defaultdict(list)
    for a, b in edges:
        adj[a].append(b)
    index, low, stack, on_stack, found = {}, {}, [], set(), []

    def visit(v):
        index[v] = low[v] = len(index)
        stack.append(v)
        on_stack.add(v)
        for w in adj[v]:
            if w not in index:
                visit(w)
                low[v] = min(low[v], low[w])
            elif w in on_stack:
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            comp = []
            while True:
                w = stack.pop()
                on_stack.discard(w)
                comp.append(w)
                if w == v:
                    break
            if len(comp) > 1:
                found.extend(comp)

    for v in modules:
        if v not in index:
            visit(v)
    return sorted(found)


def workspace_packages():
    out = subprocess.run(
        ["cargo", "metadata", "--format-version", "1", "--no-deps", "--offline"],
        cwd=ROOT, check=True, capture_output=True, text=True,
    ).stdout
    return {p["name"]: p for p in json.loads(out)["packages"]}


def check_layers(config, packages):
    failures = []
    for name in packages:
        if name not in config:
            failures.append(f"{name}: not classified in modularity/crates.toml")
    for name, cfg in config.items():
        for dep in packages[name]["dependencies"]:
            if dep["kind"] is not None or dep["name"] not in config:
                continue  # dev and build dependencies cannot form a cycle
            other = config[dep["name"]]
            if other["layer"] >= cfg["layer"]:
                failures.append(
                    f"{name} (layer {cfg['layer']}) depends on {dep['name']} (layer {other['layer']})"
                )
            if cfg["tier"] == "stable" and other["tier"] == "experimental":
                failures.append(f"stable {name} depends on experimental {dep['name']}")
    return failures


def check_registration(config, packages):
    workspace = tomllib.loads((ROOT / "Cargo.toml").read_text())["workspace"]["dependencies"]
    knope = tomllib.loads((ROOT / "knope.toml").read_text())["package"]["versioned_files"]
    knope_deps = {f["dependency"] for f in knope if isinstance(f, dict) and "dependency" in f}
    consumers = (ROOT / "scripts" / "check-fresh-consumers.sh").read_text()
    listed = set(re.search(r"crates=\((eqn[^)]*)\)", consumers).group(1).split())
    failures, waived = [], []
    for name, cfg in config.items():
        if "waiver" in cfg:
            waived.append(name)
            continue
        if packages[name]["publish"] == []:
            continue  # publish = false
        missing = []
        if cfg["tier"] != "facade":
            if name not in workspace:
                missing.append("[workspace.dependencies]")
            if name not in knope_deps:
                missing.append("knope.toml")
        if name not in listed:
            missing.append("scripts/check-fresh-consumers.sh")
        if missing:
            failures.append(f"{name}: missing from {', '.join(missing)}")
    return failures, waived


def main():
    update = "--update" in sys.argv[1:]
    config = tomllib.loads((ROOT / "modularity" / "crates.toml").read_text())["crates"]
    packages = workspace_packages()

    failures = check_layers(config, packages)
    reg_failures, waived = check_registration(config, packages)
    failures += reg_failures

    measured, rows = {}, []
    for name in sorted(config):
        modules, edges, lines = module_graph(ROOT / "crates" / name)
        cyc = cyclic_modules(modules, edges)
        measured[name] = {"edges": [f"{a} -> {b}" for a, b in edges], "cyclic": cyc}
        rows.append((name, lines, len(modules), len(edges), len(cyc)))

    if update:
        BASELINE.write_text(json.dumps(measured, indent=2, sort_keys=True) + "\n")
        print(f"wrote {BASELINE.relative_to(ROOT)}")
    else:
        base = json.loads(BASELINE.read_text())
        for name, now in measured.items():
            old = base.get(name, {"edges": [], "cyclic": []})
            failures += [f"{name}: new module dependency {e}" for e in sorted(set(now["edges"]) - set(old["edges"]))]
            failures += [f"{name}: module {m} is newly in a dependency cycle" for m in sorted(set(now["cyclic"]) - set(old["cyclic"]))]
            gone = set(old["edges"]) - set(now["edges"])
            if gone:
                print(f"notice: {name} dropped {len(gone)} module dependencies; run scripts/check-modularity.py --update to lock that in")

    table = ["| crate | non-test lines | modules | module edges | modules in a cycle |", "|---|---:|---:|---:|---:|"]
    table += [f"| {n} | {l} | {m} | {e} | {c} |" for n, l, m, e, c in rows]
    table.append(f"\nwaived registration: {', '.join(waived) if waived else 'none'}")
    report = "\n".join(table)
    print(report)
    if summary := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(summary, "a") as f:
            f.write("### Modularity\n\n" + report + "\n")

    for failure in failures:
        print(f"::error::{failure}")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
