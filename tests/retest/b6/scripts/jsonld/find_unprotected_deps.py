"""Static check for O7 / NJLD-1: in a context with "@protected": true, find the terms that
API 4.2.2 (read literally) first creates as a dependency of an earlier entry (steps 12.2, 13.4,
14.2.3, 14.2.4.2, 15.1 via IRI Expansion steps 3 and 6.3).  Such a term gets "protected" = false
(the default input) unless its own definition says "@protected": true.

Keys are visited in the order in which they appear in the JSON text (the loop of 4.1.2 step
5.13).  Scoped contexts (the "@context" of a term definition) are analysed as separate local
contexts, with their own "@protected" entry.

Usage: python -I find_unprotected_deps.py [--sorted] <context-file>...
With --sorted, keys are visited in code-point order (JSON objects are unordered, RFC 8259 §4).
"""
import json
import sys

SPECIAL = {'@base', '@direction', '@import', '@language', '@propagate', '@protected', '@version', '@vocab'}


def analyse(ctx, path, report):
    if not isinstance(ctx, dict):
        return
    ctx_prot = ctx.get('@protected') is True
    defined = {}
    prot = {}
    via = {}

    def dep(s, by):
        if not isinstance(s, str) or s.startswith('@'):
            return
        if s in ctx and s not in SPECIAL:
            if s not in defined:
                create(s, False, by)
            return
        if ':' in s[1:]:
            pre, suf = s.split(':', 1)
            if pre != '_' and not suf.startswith('//') and pre in ctx and pre not in defined:
                create(pre, False, by)

    def create(term, protected_in, by=None):
        if term in defined:
            return
        defined[term] = True
        v = ctx[term]
        if by is not None:
            via[term] = by
        if isinstance(v, str):
            v = {'@id': v}
        if not isinstance(v, dict):
            v = {}
        if '@type' in v:
            dep(v['@type'], term)
        if '@reverse' in v:
            dep(v['@reverse'], term)
        elif '@id' in v and v['@id'] != term:
            if v['@id'] is not None:
                dep(v['@id'], term)
                if ':' in term[1:-1] or '/' in term:
                    dep(term, term)
        elif ':' in term[1:]:
            pre = term.split(':', 1)[0]
            if pre in ctx and pre not in defined:
                create(pre, False, term)
        prot[term] = v['@protected'] if isinstance(v.get('@protected'), bool) else protected_in
        sc = v.get('@context')
        for i, s in enumerate(sc if isinstance(sc, list) else [sc]):
            analyse(s, path + [term + '/@context'], report)

    for k in (sorted(ctx.keys()) if SORTED else list(ctx.keys())):
        if k in SPECIAL:
            continue
        create(k, ctx_prot)
    if ctx_prot:
        for t, p in prot.items():
            if not p and t in via:
                report.append(('/'.join(path) or '(top)', t, via[t]))


SORTED = '--sorted' in sys.argv
for f in [a for a in sys.argv[1:] if a != '--sorted']:
    try:
        d = json.load(open(f))
    except Exception as e:
        print(f, 'UNREADABLE', e)
        continue
    c = d.get('@context') if isinstance(d, dict) else None
    report = []
    for i, x in enumerate(c if isinstance(c, list) else [c]):
        analyse(x, [], report)
    nprot = json.dumps(d).count('"@protected": true')
    print(f'{f}: {nprot} "@protected": true; unprotected dependency terms: {len(report)}')
    for where, t, by in report:
        print(f'   in {where}: term "{t}" (first needed by "{by}")')
