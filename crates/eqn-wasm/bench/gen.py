import json, random
random.seed(11)
def poly(deg, B, var="x"):
    cs=[random.randint(-B,B) for _ in range(deg+1)]
    if cs[-1]==0: cs[-1]=1
    return cs
def s(cs, var="x"):
    return " + ".join(f"({c})*{var}^{i}" if i else f"({c})" for i,c in enumerate(cs) if c!=0 or i==0)
def prod(*ps): return " * ".join("("+s(p)+")" for p in ps)
common=poly(8,9)
cases=[
 {"name":"factor_z_x4p1_like","op":"factor","ring":"Z","a":"x^8 - 1"},
 {"name":"factor_z_deg18","op":"factor","ring":"Z","a":prod(poly(6,9),poly(6,9),poly(6,9))},
 {"name":"factor_q_deg18","op":"factor","ring":"Q","a":prod(poly(6,9),poly(6,9),poly(6,9))},
 {"name":"factor_z_bivariate","op":"factor","ring":"Z","a":"(x^2 + x*y + y^2 + 1)*(x^3 - y^3 + 2*x*y)*(x - 2*y + 3)"},
 {"name":"gcd_z_deg16","op":"gcd","ring":"Z","a":prod(common,poly(8,9)),"b":prod(common,poly(8,9))},
 {"name":"mul_z_deg100","op":"mul","ring":"Z","a":s(poly(100,2**62)),"b":s(poly(100,2**62))},
 {"name":"expand_pow","op":"expand","ring":"Z","a":"(x + y + z + 1)^12"},
 {"name":"solve_q_quartic","op":"solve","ring":"Q","a":"x^4 - 5*x^2 + 4 = 0","b":"x"},
 {"name":"solve_q_deg12","op":"solve","ring":"Q","a":"(x - 1)*(2*x + 3)*(x^2 + 1)*(3*x - 5)*(x^4 + x + 1) = 0","b":"x"},
]
json.dump(cases,open("cases.json","w"),indent=1)
