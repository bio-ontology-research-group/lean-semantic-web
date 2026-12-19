import sys, importlib.util
spec=importlib.util.spec_from_file_location("m",sys.argv[1]); m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
C=m.C
cases=[("C(a=None, b=5) == C(a=5, b=None)  [literal clause (1): a=None identical to b=5]", C(a=None,b=5), C(a=5,b=None)),
       ("C(a=None, b=5) == C(b=5)          [None assignment equals omitted]", C(a=None,b=5), C(b=5)),
       ("C(a=1, b=5)    == C(a=2, b=5)     [different value, same slot]", C(a=1,b=5), C(a=2,b=5)),
       ("C(b=5, a=1)    == C(a=1, b=5)     [order irrelevant]", C(b=5,a=1), C(a=1,b=5))]
for t,x,y in cases: print(t, "->", x==y)
