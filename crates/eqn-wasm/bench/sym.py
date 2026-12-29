import json,time,sympy
from sympy import Poly, symbols, sympify, factor_list, gcd, solve, expand, QQ, ZZ
x,y,z=symbols("x y z")
cases=json.load(open("cases.json"))
def best(f,reps=3):
    b=1e9
    for _ in range(reps):
        t=time.perf_counter(); f(); b=min(b,time.perf_counter()-t)
    return b*1e3
for c in cases:
    dom = ZZ if c["ring"]=="Z" else QQ
    def run():
        if c["op"]=="solve":
            e=sympify(c["a"].split("=")[0]); 
            return Poly(e,x,domain=QQ).ground_roots()  # rational roots only (like eqn over Q)
        a=Poly(sympify(c["a"].replace("^","**")),domain=dom)
        if c["op"]=="factor": return a.factor_list()
        if c["op"]=="expand": return a.as_expr()
        b=Poly(sympify(c["b"].replace("^","**")),domain=dom)
        return a.gcd(b) if c["op"]=="gcd" else a*b
    print(c["name"], f"{best(run):.3f}")
