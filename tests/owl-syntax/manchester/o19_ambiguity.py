"""Count parses of factAnnotatedList (Manchester Note 2.1/2.2/2.5 meta-productions) over abstract tokens.
Tokens: A = 'Annotations:', ',' , I = IRI, L = literal.
annotation ::= I (I | L)        (annotationPropertyIRI annotationTarget; nodeID folded into I)
fact       ::= ['not'] I (I | L) (objectPropertyFact | dataPropertyFact; 'not' omitted)
annotations ::= A annotationAnnotatedList
XAnnotatedList ::= [annotations] X { ',' [annotations] X }
Exhaustive over all token strings up to length N: prints any string with more than one parse."""
import itertools, functools, sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 10
def run(toks):
    toks = tuple(toks)
    @functools.lru_cache(None)
    def elem(i):  # returns dict end->count for annotation/fact (same shape)
        if i + 1 < len(toks) and toks[i] == 'I' and toks[i+1] in ('I', 'L'): return {i+2: 1}
        return {}
    @functools.lru_cache(None)
    def anns(i):  # 'A' annotationAnnotatedList
        if i < len(toks) and toks[i] == 'A': return alist(i+1)
        return {}
    @functools.lru_cache(None)
    def item(i):  # [annotations] X
        r = dict(elem(i))
        for j, c in anns(i).items():
            for k, d in elem(j).items(): r[k] = r.get(k, 0) + c*d
        return r
    @functools.lru_cache(None)
    def alist(i):  # item { ',' item }
        r = {}
        for j, c in item(i).items():
            r[j] = r.get(j, 0) + c
            if j < len(toks) and toks[j] == ',':
                for k, d in alist(j+1).items(): r[k] = r.get(k, 0) + c*d
        return r
    return alist(0).get(len(toks), 0)
amb = 0; total = 0
for n in range(1, N+1):
    for t in itertools.product('AI,L', repeat=n):
        c = run(t)
        if c: total += 1
        if c > 1: amb += 1; print('AMBIGUOUS', ' '.join(t), c)
print('strings with a parse:', total, 'ambiguous:', amb, 'max length', N)
