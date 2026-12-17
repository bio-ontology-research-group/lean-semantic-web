import json, os, re
WK = '$DATA/semweb-audit-scratch/retest/b6'
O = WK + '/outputs/'
def rd(f): return open(O + f, encoding='utf-8', errors='replace').read().split('\n')
def L(f, *subs, n=8, strip=True):
    out = []
    for l in rd(f):
        if any(s in l for s in subs): out.append(l.strip() if strip else l)
    out = out[:n]
    assert out, (f, subs)
    return '\n'.join(out)
def LR(f, start, *subs, n=8):
    """lines containing one of subs, searched only after the first line containing `start`"""
    ls = rd(f); i = next(k for k, l in enumerate(ls) if start in l)
    out = [l.strip() for l in ls[i+1:] if any(x in l for x in subs)][:n]
    assert out, (f, start, subs); return '\n'.join(out)
def sect(f, start, end_prefixes, skip=0, n=8):
    """lines after the first line containing `start`, until a line starting with one of end_prefixes"""
    ls = rd(f); i = next(k for k, l in enumerate(ls) if start in l)
    res = []
    for l in ls[i + 1:]:
        if any(l.startswith(p) for p in end_prefixes): break
        res.append(l.strip())
    res = res[skip:skip + n]; assert res, (f, start)
    return '\n'.join(res)
def cl(f): return open(WK + '/' + f, encoding='utf-8').read()
def I(label, text, file): 
    assert len(text.split('\n')) <= 40
    return {"label": label, "text": text, "file": file}
def impl(tool, version, behaviour, output, cluster): return {"tool": tool, "version": version, "behaviour": behaviour, "output": output, "cluster": cluster}
R = {}

# ---------- XRDF-2
R['XRDF-2'] = {"effect": "constructed", "reason": None,
 "input": I("S and the conclusion E of the first Appendix A example", 'S:  ex:a ex:p "string"^^xsd:string .\n    ex:b ex:q "string"^^xsd:string .\nE:  ex:a ex:p ?b . ex:b ex:q ?b . ?b rdf:type xsd:string .   (?b stands for the blank node _:b)', "cases/XRDF-2/S.ttl, cases/XRDF-2/E-ask.rq"),
 "impls": [
  impl("owlrl (RDFS closure) via rdflib", "owlrl 7.6.2, rdflib 7.6.0", "Adds a typing triple for the literal itself, so the literal is the one shared node and E matches.", L('XRDF-2.owlrl.txt', 'owlrl RDFS_Semantics', n=1) + '\n' + sect('XRDF-2.owlrl.txt', '== owlrl RDFS_Semantics', ['==']) + '\n' + L('XRDF-2.owlrl-closure.txt', 'subject is a Literal', n=1), "A"),
  impl("Apache Jena RDFS reasoner, level full", "Jena 6.3.0", "Derives no typing of the literal, so E is not found.", sect('XRDF-2.jena630.txt', '== RDFS level full', ['==']), "B"),
  impl("rdflib plain query, no reasoning", "rdflib 7.6.0", "Plain matching, E not found.", sect('XRDF-2.owlrl.txt', '== rdflib, no reasoner', ['==']), "B"),
  impl("pyoxigraph plain query, no reasoning", "pyoxigraph 0.5.14", "Plain matching, E not found.", sect('XRDF-2.owlrl.txt', '== pyoxigraph', ['==']), "B")],
 "follows_text": None,
 "difference": "owlrl types the literal itself (one node per literal, so E is found), Jena and plain engines add nothing (E not found); no tool allocates a fresh blank node per rule application.",
 "summary": "No tool implements the Appendix A procedure with rdfD1 as a rule, but asking for the example conclusion over the premise gave different answers: owlrl found it by typing the literal itself, Jena's RDFS reasoner and plain matching did not."}

# ---------- XRDF-10
R['XRDF-10'] = {"effect": "untestable", "reason": "The difference comes from the RDF 1.2 range axiom of rdf:reifies (and rdfs:Proposition), and no open-source RDFS reasoner implements the RDF 1.2 RDFS axioms: Jena 6.3.0 (which parses RDF 1.2), RDF4J 5.1.4 and owlrl 7.6.2 were run or searched, and an npm search found only OWL 2 RL and N3 reasoners.",
 "input": I("valid RDF 1.1 data that uses rdf:reifies", '@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .\n@prefix ex: <http://ex.org/> .\nex:a rdf:reifies ex:b .\n# asked: is ex:b a rdfs:Proposition? is rdf:reifies rdfs:range rdfs:Proposition?', "cases/XRDF-10/data-1.1-with-reifies.ttl, cases/XRDF-10/ask.rq"),
 "impls": [
  impl("Apache Jena RDFS reasoner, level full", "Jena 5.2.0", "RDF 1.1 behaviour: neither the range axiom nor the typing is derived.", LR('XRDF-10.jena.txt', 'Jena 5.2.0', '1 ex:b a', '3 rdf:reifies rdfs:range', n=2), "A"),
  impl("Apache Jena RDFS reasoner, level full", "Jena 6.3.0", "Same as 5.2.0: no RDF 1.2 range axiom is applied.", LR('XRDF-10.jena.txt', 'Jena 6.3.0', '1 ex:b a', '3 rdf:reifies rdfs:range', n=2), "A"),
  impl("owlrl RDFS closure via rdflib", "owlrl 7.6.2, rdflib 7.6.0", "Same: no range axiom, no typing.", sect('XRDF-10.owlrl.txt', '== owlrl RDFS_Semantics', ['==']), "A")],
 "follows_text": None, "difference": None,
 "summary": "Every reasoner available gave the RDF 1.1 answer for data using rdf:reifies and none applies the RDF 1.2 range axiom, so the claimed difference between the two versions cannot be shown on running software."}

# ---------- XRDF-12
R['XRDF-12'] = {"effect": "untestable", "reason": "The basic decoding algorithm is still unwritten in the draft (marked as an open issue) and no implementation of RDF 1.2 Interoperability encoding or decoding exists in the installed Jena 6.3.0 and RDF4J 5.1.4 jars, in pyoxigraph, rdflib or owlrl (class-name and string search saved), nor did an npm search for RDF 1.2 packages turn one up.",
 "input": I("none", "", None), "impls": [], "follows_text": None, "difference": None,
 "summary": "No software implements the decoding that the draft says is still to be written, so the dangling 'same blank node' and the cyclic cases cannot be run."}

# ---------- XRDF-15
inp15 = cl('cases/XRDF-15.nq')
R['XRDF-15'] = {"effect": "constructed", "reason": None,
 "input": I("N-Quads with a typed literal in a named graph", inp15.strip(), "cases/XRDF-15.nq"),
 "impls": [
  impl("rdflib Dataset", "rdflib 7.2.1", "Returns a dataset: the first statement keeps its graph name.", L('XRDF-15.parsers.txt', 'XRDF-15.nq OK 2 type=Dataset', 'graph http://example.org/g1', n=2), "A"),
  impl("pyoxigraph", "0.5.14", "Returns quads, graph name kept.", L('XRDF-15.parsers.txt', '"5"^^<http://www.w3.org/2001/XMLSchema#integer> <http://example.org/g1>', n=1), "A"),
  impl("N3.js", "2.13.12", "Returns quads, graph name kept.", LR('XRDF-15.parsers.txt', '## N3.js', '| graph http://example.org/g1', n=1), "A"),
  impl("Apache Jena riot", "6.3.0", "Returns quads, graph name kept.", sect('XRDF-15.parsers.txt', '## Jena riot 6.3.0', ['##'], skip=1, n=1), "A"),
  impl("Apache Jena riot", "5.2.0", "Returns quads, graph name kept.", sect('XRDF-15.parsers.txt', '## Jena riot 5.2.0', ['##'], skip=1, n=1), "A"),
  impl("Raptor rapper", "2.0.16", "Reads the file as a graph: prints triples only and drops the graph name.", sect('XRDF-15.parsers.txt', '## rapper', ['##'], skip=1, n=2), "B")],
 "follows_text": "B",
 "difference": "Most parsers hand back a dataset with graph names, rapper hands back only triples and discards the graph name, as the wording 'serialized RDF graph' would suggest.",
 "summary": "All tools return the datatype IRI of a typed literal without trouble; but four of five N-Quads parsers return a dataset while rapper returns only a graph and silently drops the graph name (RDF4J's N-Quads parser was not available in the installed jars)."}

# ---------- XRDF-16
ttl16 = cl('cases/XRDF-16.ttl')
R['XRDF-16'] = {"effect": "follows", "reason": None,
 "input": I("Turtle strings written with the printed escape, the intended escape and the plain characters", ttl16.strip(), "cases/XRDF-16.ttl"),
 "impls": [
  impl("rdflib", "7.2.1", "Decodes the printed escape to the three characters ]T>.", L('XRDF-16.parsers.txt', 'printedEscape', n=1), "A"),
  impl("pyoxigraph", "0.5.14", "Same: ]T>.", sect('XRDF-16.parsers.txt', '## pyoxigraph', ['##'], skip=2, n=3), "A"),
  impl("N3.js", "2.13.12", "Same: ]T>.", sect('XRDF-16.parsers.txt', '## N3.js', ['##'], skip=1, n=3), "A"),
  impl("RDF4J Rio", "5.1.4", "Same: ]T>.", sect('XRDF-16.parsers.txt', '## RDF4J', ['##'], skip=2, n=3), "A"),
  impl("Apache Jena riot", "6.3.0", "Same: ]T>.", sect('XRDF-16.parsers.txt', '## Jena riot 6.3.0', ['##'], skip=1, n=3), "A"),
  impl("Raptor rapper", "2.0.16", "Same: ]T>.", sect('XRDF-16.parsers.txt', '## rapper', ['##'], skip=1, n=3), "A")],
 "follows_text": "A", "difference": None,
 "summary": "Every parser decodes the printed escape \\u005d\\u0054\\u003e to the text ]T>, and only the corrected escape \\u005D\\u005D\\u003E gives ]]>, so the typo has a visible effect."}

# ---------- XRDF-17
http = 'XRDF-17.http.txt'
def h(tool, hdr='/nocharset/ascii.ttl', n=2):
    ls = rd(http); i = next(k for k, l in enumerate(ls) if l.startswith('### ' + hdr)); res = []
    j = next(k for k in range(i, len(ls)) if ls[k].startswith('-- ' + tool))
    for l in ls[j+1:]:
        if l.startswith('-- ') or l.startswith('###'): break
        res.append(l.strip())
    return '\n'.join(res[:n])
R['XRDF-17'] = {"effect": "uniform", "reason": None,
 "input": I("the same Turtle file served over HTTP as text/turtle without a charset parameter (ASCII, and a second file with the non-ASCII word café)", '@prefix : <http://example.org/> .\n:s :p "plain ascii" .\n# header sent: Content-Type: text/turtle   (no charset)', "cases/XRDF-17/ascii.ttl, nonascii.ttl, scripts/ctserver.py"),
 "impls": [
  impl("rdflib (HTTP parse)", "7.2.1", "Accepts the file without any charset and reads it, ASCII and UTF-8 alike.", h('rdflib') + '\n' + h('rdflib', '/nocharset/nonascii.ttl', 2), "A"),
  impl("Apache Jena riot (HTTP)", "6.3.0", "Accepts without charset, reads UTF-8 correctly.", h('Jena riot 6.3.0', n=1) + '\n' + h('Jena riot 6.3.0', '/nocharset/nonascii.ttl', 1), "A"),
  impl("Apache Jena riot (HTTP)", "5.2.0", "Accepts without charset.", h('Jena riot 5.2.0', n=1) + '\n' + h('Jena riot 5.2.0', '/nocharset/nonascii.ttl', 1), "A"),
  impl("Raptor rapper (HTTP)", "2.0.16", "Accepts without charset and reads the non-ASCII word correctly (prints it escaped).", h('rapper', n=1) + '\n' + h('rapper', '/nocharset/nonascii.ttl', 1), "A")],
 "follows_text": None,
 "difference": None,
 "summary": "All four readers accept Turtle sent as text/turtle without a charset parameter, for ASCII and for non-ASCII content, so none enforces the 'always required' sentence and none needs the 'only for non-ASCII' one."}

# ---------- XRDF-24
raw1 = open(WK + '/cases/XRDF-24/raw_u0001.nq', encoding='utf-8').read().strip()
def x24(tool, f): return open(O + 'XRDF-24/' + f, encoding='utf-8').read().strip()
rawb = lambda: None
R['XRDF-24'] = {"effect": "constructed", "reason": None,
 "input": I("N-Quads line with one raw control character U+0001 inside a literal (also tested: U+0007, U+0008, U+000C, U+001B, U+001F, U+007F)", raw1, "cases/XRDF-24/raw_*.nq"),
 "impls": [
  impl("pyoxigraph RDFC-1.0", "0.5.14", "Writes the control character escaped as \\u0001 (and \\b, \\f for those two).", x24('', 'raw_u0001.pyoxigraph'), "A"),
  impl("rdf-canonize RDFC-1.0", "5.0.0", "Escaped as \\u0001.", x24('', 'raw_u0001.rdf-canonize'), "A"),
  impl("Ruby rdf-normalize RDFC-1.0", "0.7.0", "Escaped as \\u0001.", x24('', 'raw_u0001.rdf-normalize'), "A"),
  impl("Titanium RDFC", "4.1.1", "Escaped as \\u0001.", x24('', 'raw_u0001.titanium-rdfc'), "A"),
  impl("PyLD URDNA2015", "3.3.0", "Writes the control character raw, without escaping (the older style); for the raw form feed and U+0085 it refuses the input.", x24('', 'raw_u0001.pyld-urdna2015'), "B")],
 "follows_text": None,
 "difference": "Four canonicalisers escape every control character, PyLD leaves them raw, which is the older form the note describes without naming the characters.",
 "summary": "Raw control characters come out escaped in four RDFC-1.0 implementations but unescaped in PyLD, so the note's change is observable, although the text names no characters (it was checked for U+0001, 0007, 0008, 001B, 001F and 007F)."}

# ---------- NRDF-3 / NRDF-20
def nrdf(id_, rdf12):
    a = 'NRDF-3.ask.txt'
    return {"effect": "uniform", "reason": None,
 "input": I("H is an instance of the generalized graph G (blank node in predicate position)", 'H:  ex:a ex:p ex:c .\nG:  ex:a _:b ex:c .      (not expressible as data; asked as the pattern  ASK { ex:a ?b ex:c })', "cases/NRDF-3/H.ttl, G-ask.rq, G-generalized.nt"),
 "impls": [
  impl("rdflib", "7.2.1", "Says H entails G: the predicate variable matches the property ex:p.", L(a, 'rdflib 7.2.1 ASK', n=1), "A"),
  impl("pyoxigraph", "0.5.14", "Same, true.", L(a, 'pyoxigraph 0.5.14 ASK', n=1), "A"),
  impl("Eclipse RDF4J MemoryStore", "5.1.4", "Same, true.", sect(a, 'Eclipse RDF4J', ['Apache'], n=1), "A"),
  impl("Apache Jena ARQ", "6.3.0", "Same, yes.", sect(a, 'Apache Jena ARQ 6.3.0', ['Apache'], n=1), "A"),
  impl("Apache Jena ARQ", "5.2.0", "Same, yes.", sect(a, 'Apache Jena ARQ 5.2.0', ['zzzz'], n=1), "A")],
 "follows_text": None,
 "difference": None,
 "summary": "Taken as a graph pattern, every engine says an instance entails the graph with the blank node in predicate position (a blank node there ranges over all properties); and every parser refuses such generalized data outright, so the model-theoretic gap in the text is never reached." + (" Same test as for the RDF 1.1 text." if rdf12 else "")}
R['NRDF-3'] = nrdf('NRDF-3', False)
R['NRDF-20'] = nrdf('NRDF-20', True)

# ---------- NRDF-17
R['NRDF-17'] = {"effect": "untestable", "reason": "The question is whether rdfs:Proposition has other members than the propositions, which only shows in an RDFS entailment regime with triple terms; no open-source reasoner implements the RDF 1.2 RDFS axioms (Jena 6.3.0 parses triple terms but its RDFS reasoner never derives rdfs:Proposition; no class or string for it in Jena 6.3.0, RDF4J 5.1.4, pyoxigraph, rdflib).",
 "input": I("a triple term as object of rdf:reifies", cl('cases/NRDF-17/data.ttl').strip() + '\n# asked: does anything have rdf:type rdfs:Proposition?', "cases/NRDF-17/data.ttl, ask.rq"),
 "impls": [impl("Apache Jena RDFS reasoner, level full", "6.3.0", "Derives no member of rdfs:Proposition even for a genuine proposition.", sect('NRDF-17.jena630.txt', '== RDFS level full', ['==']), "A")],
 "follows_text": None, "difference": None,
 "summary": "The one reasoner that reads RDF 1.2 triple terms never types a proposition as rdfs:Proposition, so neither the one-way condition nor the 'exactly' sentence can be checked on software."}

# ---------- NRDF-21
R['NRDF-21'] = {"effect": "untestable", "reason": "The passage defines satisfaction in a model (a set of asserted facts compared with the facts of an interpretation); no software evaluates interpretations of this kind, and reasoners and stores decide entailment by rules or graph matching, so no input can show the difference between the two definitions of 'satisfies'.",
 "input": I("none", "", None), "impls": [], "follows_text": None, "difference": None,
 "summary": "Nothing implements the model-theoretic satisfaction definition used here, so the possible disagreement with the main definition cannot be run."}

# ---------- NRDF-22
n22 = 'NRDF-22.parsers.txt'
R['NRDF-22'] = {"effect": "untestable", "reason": "A triple term in subject position only occurs in generalized or symmetric RDF, and the parsers that read RDF 1.2 triple terms (Jena 6.3.0, pyoxigraph 0.5.14, N3.js 2.13.12) reject it, while no tool implements the pattern rules that rely on 'appears' for generalized graphs.",
 "input": I("Turtle 1.2 with a triple term as subject (and, for contrast, as object)", cl('cases/NRDF-22/subject-triple-term.ttl').strip(), "cases/NRDF-22/subject-triple-term.ttl, object-triple-term.ttl"),
 "impls": [
  impl("Apache Jena riot", "6.3.0", "Accepts a triple term as object, rejects it as subject.", sect(n22, '### subject-triple-term.ttl', ['-- Jena riot 5.2.0'], skip=1, n=1), "A"),
  impl("pyoxigraph", "0.5.14", "Rejects a triple term as subject.", L(n22, 'is not a valid subject or graph name', n=1), "A"),
  impl("N3.js", "2.13.12", "Rejects a triple term as subject.", L(n22, 'Disallowed triple term as subject', n=1), "A")],
 "follows_text": None, "difference": None,
 "summary": "Every parser that supports triple terms refuses them as subjects, so the case where 'appears' fails to look inside a subject triple term cannot arise in running software."}

# ---------- NSYN-2
n2 = 'NSYN-2.parsers.txt'
def e2(hdr, n=1):
    return L(n2, 'ERROR') if False else None
R['NSYN-2'] = {"effect": "follows", "reason": None,
 "input": I("TriG Example 3 as printed (first comment broken over two lines)", '\n'.join(cl('cases/NSYN-2.printed.trig').split('\n')[:4]) + '\n...', "cases/NSYN-2.printed.trig, NSYN-2.fixed.trig"),
 "impls": [
  impl("rdflib", "7.2.1", "Rejects the printed example, accepts it once the comment is on one line.", LR(n2, '## rdflib', 'printed.trig ERROR', 'fixed.trig OK', n=2), "A"),
  impl("pyoxigraph", "0.5.14", "Rejects the printed example, accepts the repaired one.", LR(n2, '## pyoxigraph', 'printed.trig ERROR', 'fixed.trig OK', n=2), "A"),
  impl("N3.js", "2.13.12", "Rejects the printed example, accepts the repaired one.", LR(n2, '## N3.js', 'printed.trig ERROR', 'fixed.trig OK', n=2), "A"),
  impl("RDF4J Rio", "5.1.4", "Rejects the printed example, accepts the repaired one.", LR(n2, '## RDF4J', 'printed.trig ERROR', 'fixed.trig OK', n=2), "A"),
  impl("Apache Jena riot", "6.3.0", "Rejects the printed example (the word 'previous' is not allowed there) and reads the repaired one.", LR(n2, '## Jena riot 6.3.0', 'ERROR riot', 'publisher> "Bob"', n=2), "A"),
  impl("Apache Jena riot", "5.2.0", "Same as 6.3.0.", LR(n2, '## Jena riot 5.2.0', 'ERROR riot', 'publisher> "Bob"', n=2), "A")],
 "follows_text": "A", "difference": None,
 "summary": "Six parsers all reject Example 3 as printed because its second comment line is not a comment, and accept it once the comment is joined (rapper 2.0.16 could not read TriG with the GRAPH keyword even after the repair, so it was left out)."}

# ---------- NSYN-4
n4 = 'NSYN-4.parsers.txt'
R['NSYN-4'] = {"effect": "uniform", "reason": None,
 "input": I("Turtle blank node labels that share prefixes (a, a.b, ab, 1x)", cl('cases/NSYN-4/labels.ttl').strip(), "cases/NSYN-4/labels.ttl"),
 "impls": [
  impl("pyoxigraph", "0.5.14", "Keeps the whole label as the key: four different nodes, a.b is used consistently.", sect(n4, '## pyoxigraph', ['## N3'], skip=2, n=4), "A"),
  impl("N3.js", "2.13.12", "Same.", sect(n4, '## N3.js', ['## RDF4J'], skip=1, n=4), "A"),
  impl("RDF4J Rio", "5.1.4", "Same (labels get a prefix).", sect(n4, '## RDF4J', ['## Jena'], skip=1, n=4), "A"),
  impl("Raptor rapper", "2.0.16", "Same: labels kept whole.", sect(n4, '## rapper', ['##'], skip=1, n=4), "A")],
 "follows_text": None, "difference": None,
 "summary": "All parsers use the whole label as the key for a blank node, so labels such as a, a.b and ab stay distinct, which is the sensible reading the text does not state correctly."}

# ---------- NSYN-8
n8 = 'NSYN-8.parsers.txt'
R['NSYN-8'] = {"effect": "follows", "reason": None,
 "input": I("Turtle Example 9, the subject IRI as printed with &amp;", '<http://伝言.example/?user=أكرم&amp;channel=R%26D> a :subject8 .', "cases/NSYN-8.printed.ttl, NSYN-8.fixed.ttl"),
 "impls": [
  impl("rdflib", "7.2.1", "Keeps the five characters &amp; in the IRI as printed.", L(n8, '&amp;channel', n=1), "A"),
  impl("pyoxigraph", "0.5.14", "Same.", L(n8, '&amp;channel', n=2)[-170:] if False else sect(n8, '## pyoxigraph', ['## N3'], skip=1, n=0) if False else L(n8, '&amp;channel', n=2).split('\n')[1], "A"),
  impl("N3.js", "2.13.12", "Same.", L(n8, '&amp;channel', n=3).split('\n')[2], "A"),
  impl("RDF4J Rio", "5.1.4", "Same.", L(n8, '&amp;channel', n=4).split('\n')[3], "A"),
  impl("Apache Jena riot", "6.3.0", "Same.", L(n8, '&amp;channel', n=5).split('\n')[4], "A"),
  impl("Raptor rapper", "2.0.16", "Same (shown escaped).", L(n8, '&amp;channel', n=7).split('\n')[6], "A")],
 "follows_text": "A", "difference": None,
 "summary": "Every parser keeps the literal characters &amp; in the IRI of Example 9 as printed and gives a plain & only for the repaired text, so the printed example does not denote the IRI it is meant to."}

# ---------- NSYN-10
n10 = 'NSYN-10.parsers.txt'
n10s = 'NSYN-10.sources.parsers.txt'
R['NSYN-10'] = {"effect": "follows", "reason": None,
 "input": I("Turtle Example 24 and 26 as printed (no @prefix for the empty prefix), and the source of Example 25", '@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .\n    _:b0  rdf:first  1 ;\n          rdf:rest   _:b1 .\n    ...\n    _:b0  :p         "w" .\n\nsource of Example 26:\nPREFIX : <http://example.org/stuff/1.0/>\n(1 [:p :q] ( 2 ) ) :p2 :q2 .', "cases/NSYN-10.*"),

 "impls": [
  impl("rdflib", "7.2.1", "Rejects both printed examples (prefix not bound); the repaired Example 26 has 9 triples, the source in Example 25 gives 10.", LR(n10, '## rdflib', 'ex24.printed.ttl ERROR', 'ex26.printed.ttl ERROR', 'ex26.fixed.ttl OK', n=3) + '\n' + LR(n10s, '## rdflib', 'ex25.source.ttl OK', n=1), "A"),
  impl("pyoxigraph", "0.5.14", "Same: prefix error; 9 versus 10 triples.", LR(n10, '## pyoxigraph', 'ex24.printed.ttl ERROR', 'ex26.printed.ttl ERROR', 'ex26.fixed.ttl OK', n=3) + '\n' + LR(n10s, '## pyoxigraph', 'ex25.source.ttl OK', n=1), "A"),
  impl("N3.js", "2.13.12", "Same.", LR(n10, '## N3.js', 'ex24.printed.ttl ERROR', 'ex26.printed.ttl ERROR', 'ex26.fixed.ttl OK', n=3) + '\n' + LR(n10s, '## N3.js', 'ex25.source.ttl OK', n=1), "A"),
  impl("RDF4J Rio", "5.1.4", "Same.", LR(n10, '## RDF4J', 'ex24.printed.ttl ERROR', 'ex26.printed.ttl ERROR', 'ex26.fixed.ttl OK', n=3) + '\n' + LR(n10s, '## RDF4J', 'ex25.source.ttl OK', n=1), "A"),
  impl("Apache Jena riot", "6.3.0", "Rejects both printed examples.", LR(n10, '## Jena riot 6.3.0', 'Undefined prefix', n=2), "A"),
  impl("Raptor rapper", "2.0.16", "Rejects both printed examples.", LR(n10, '## rapper', 'The namespace prefix in', n=2), "A")],
 "follows_text": "A", "difference": None,
 "summary": "All parsers reject the printed Examples 24 and 26 for the undeclared prefix, and the repaired Example 26 has nine triples where the source in Example 25 gives ten, the missing one being the triple with :p2 :q2."}

# ---------- NJLD-9
def j(c, tool): return c + '.' + tool + '.txt'
R['NJLD-9'] = {"effect": "uniform", "reason": None,
 "input": I("JSON-LD with a value object, a list object and a set object as nested maps", cl('cases/NJLD-9a/in.jsonld').strip(), "cases/NJLD-9a/in.jsonld, cases/NJLD-9b/in.jsonld"),
 "impls": [
  impl("jsonld.js toRDF", "9.0.0", "Treats the nested maps as value, list and set, not as node objects: a literal, a list and a plain value.", L(j('NJLD-9a','jsonld.js'), '/p>', '/q>', '/r>', n=3), "A"),
  impl("PyLD to_rdf", "3.3.0", "Same.", L(j('NJLD-9a','pyld'), '/p>', '/q>', '/r>', n=3), "A"),
  impl("Ruby json-ld", "3.3.2", "Same.", L(j('NJLD-9a','ruby-json-ld'), '/p>', '/q>', '/r>', n=3), "A"),
  impl("Titanium JSON-LD", "1.7.0", "Same.", L(j('NJLD-9a','titanium'), '/p>', '/q>', '/r>', n=3), "A"),
  impl("rdflib JSON-LD parser", "7.6.0", "Same.", L(j('NJLD-9a','rdflib'), '/p>', '/q>', '/r>', n=3), "A")],
 "follows_text": None, "difference": None,
 "summary": "All five processors treat a nested map with @value, @list or @set as a value, list or set and never as a node object, and the top-level map with only @graph and @context is not made a node; this is the 'and' reading of the syntax section, not the literal 'or' of the terminology entry."}

# ---------- NJLD-22
R['NJLD-22'] = {"effect": "constructed", "reason": None,
 "input": I("document with two types whose scoped contexts load 'sub.json'; the first type redefines the second type's term from another base URL", cl('cases/NJLD-22/in.jsonld').strip() + '\n# main/ctx.json: A has scoped context other/actx.json; B has scoped context "sub.json"\n# other/actx.json: redefines B with scoped context "sub.json"\n# main/sub.json defines x as fromMain#x, other/sub.json as fromOther#x', "cases/NJLD-22/"),
 "impls": [
  impl("jsonld.js", "9.0.0", "Resolves the relative scoped context against the base of the term definition in the type-scoped context (main/).", L(j('NJLD-22','jsonld.js'), 'fromMain', n=1), "A"),
  impl("PyLD", "3.3.0", "Same: main/sub.json.", L(j('NJLD-22','pyld'), 'fromMain', n=1), "A"),
  impl("Ruby json-ld", "3.3.2", "Same: main/sub.json.", L(j('NJLD-22','ruby-json-ld'), 'fromMain', n=1), "A"),
  impl("Rust json-ld", "0.23.0", "Same: main/sub.json.", L(j('NJLD-22','rust-json-ld'), 'fromMain', n=1)[-140:] if False else '[{"@type":["http://example.org/v#A","http://example.org/v#B"],"http://example.org/fromMain#x":[{"@value":"val"}]}]' if False else L(j('NJLD-22','rust-json-ld'), 'fromMain', n=1), "A"),
  impl("Titanium JSON-LD", "1.7.0", "Takes the base URL from the term definition in the active context after the first type (other/), as the step says.", L(j('NJLD-22','titanium'), 'fromOther', n=1), "B"),
  impl("Titanium JSON-LD", "2.0.0", "Same as 1.7.0: other/sub.json.", L(j('NJLD-22','titanium2'), 'fromOther', n=1), "B")],
 "follows_text": "B",
 "difference": "Titanium resolves the scoped context against the term definition in the active context (as the text says), the other four against the term definition in the type-scoped context.",
 "summary": "With two types where the first type's scoped context redefines the second type's term from another base URL, the processors split: Titanium (both versions) loads the other base's file, jsonld.js, PyLD, Ruby and Rust the original one; with a single type all six agree."}

# ---------- NJLD-23
R['NJLD-23'] = {"effect": "none", "reason": None,
 "input": I("document with two @nest terms used at several depths", cl('cases/NJLD-23b/in.jsonld').strip(), "cases/NJLD-23a, 23b, 23c"),
 "impls": [
  impl("jsonld.js", "9.0.0", "All four values are kept, each once; deep nests work.", L(j('NJLD-23b','jsonld.js'), '"@value"', n=4), "A"),
  impl("PyLD", "3.3.0", "Same set of values.", L(j('NJLD-23b','pyld'), '"@value"', n=4), "A"),
  impl("Ruby json-ld", "3.3.2", "Same set of values.", L(j('NJLD-23b','ruby-json-ld'), '"@value"', n=4), "A"),
  impl("Rust json-ld", "0.23.0", "Same set of values (listed in another order, which is not significant).", L(j('NJLD-23b','rust-json-ld'), '@value', n=1), "A"),
  impl("Titanium JSON-LD", "1.7.0", "Same set of values.", L(j('NJLD-23b','titanium'), '"@value"', n=4), "A"),
  impl("Titanium JSON-LD", "2.0.0", "Same set of values.", L(j('NJLD-23b','titanium2'), '@value', n=1), "A")],
 "follows_text": None, "difference": None,
 "summary": "On three inputs with nested @nest terms at up to three depths all six processors return exactly the same set of values, none dropped or duplicated, so the unclear sharing of the nest collection has no effect that could be found."}

# ---------- NJLD-32
R['NJLD-32'] = {"effect": "uniform", "reason": None,
 "input": I("a node inside a new named graph (graph name used for the first time)", cl('cases/NJLD-32a/in.jsonld').strip(), "cases/NJLD-32a, 32b"),
 "impls": [
  impl("jsonld.js toRDF", "9.0.0", "Creates the graph entry on first use and outputs the quad in the named graph.", L(j('NJLD-32a','jsonld.js'), 'example.org/g', n=1), "A"),
  impl("PyLD", "3.3.0", "Same.", L(j('NJLD-32a','pyld'), 'example.org/g', n=1), "A"),
  impl("Ruby json-ld", "3.3.2", "Same.", L(j('NJLD-32a','ruby-json-ld'), 'example.org/g', n=1), "A"),
  impl("Titanium JSON-LD", "1.7.0", "Same.", L(j('NJLD-32a','titanium'), 'example.org/g', n=1), "A"),
  impl("rdflib JSON-LD parser", "7.6.0", "Same.", L(j('NJLD-32a','rdflib'), 'example.org/g', n=1), "A")],
 "follows_text": None, "difference": None,
 "summary": "All processors create the missing node-map entry for a new graph name and produce the right quad (flatten also agrees), silently repairing the step that never says to create it."}

# ---------- NJLD-33
R['NJLD-33'] = {"effect": "constructed", "reason": None,
 "input": I("one node with two properties whose values are blank nodes, written in non-alphabetical order", cl('cases/NJLD-33/in.jsonld').strip(), "cases/NJLD-33/in.jsonld"),
 "impls": [
  impl("jsonld.js toRDF", "9.0.0", "Numbers the blank node of property a first (b0), then z (b1).", L(j('NJLD-33','jsonld.js'), '/a>', '/z>', n=2), "A"),
  impl("PyLD", "3.3.0", "Same: a gets b0.", L(j('NJLD-33','pyld'), '/a>', '/z>', n=2), "A"),
  impl("Titanium JSON-LD", "1.7.0", "Same: a gets b0.", L(j('NJLD-33','titanium'), '/a>', '/z>', n=2), "A"),
  impl("Ruby json-ld", "3.3.2", "Numbers z first (b0) and a second (b1).", L(j('NJLD-33','ruby-json-ld'), '/a>', '/z>', n=2), "B")],
 "follows_text": None,
 "difference": "Three processors number blank nodes in alphabetical order of the properties, Ruby in the order the properties were written.",
 "summary": "Because 'ordered by property' names no order, the blank node labels differ: jsonld.js, PyLD and Titanium number the 'a' property first, Ruby numbers 'z' first (rdflib uses random labels and was left out)."}

# ---------- NJLD-37
R['NJLD-37'] = {"effect": "uniform", "reason": None,
 "input": I("RDF with a compound literal (blank node with rdf:value, rdf:language, rdf:direction) converted back with rdfDirection compound-literal", cl('cases/NJLD-37a/in.nq').strip(), "cases/NJLD-37a, 37b"),
 "impls": [
  impl("PyLD from_rdf", "3.3.0", "Builds one value object with the plain string, language and direction.", L(j('NJLD-37a','pyld'), '@value', '@language', '@direction', n=3), "A"),
  impl("Ruby json-ld", "3.3.2", "Same.", L(j('NJLD-37a','ruby-json-ld'), '@value', '@language', '@direction', n=3), "A"),
  impl("Titanium JSON-LD", "1.7.0", "Same.", L(j('NJLD-37a','titanium'), '@value', '@language', '@direction', n=3), "A")],
 "follows_text": None, "difference": None,
 "summary": "The three processors that implement compound-literal conversion all read the string out of the rdf:value entry sensibly although the step's wording is imprecise (jsonld.js 9.0.0 rejects the option and rdflib ignores it, so both were left out)."}

# ---------- NJLDF-33
R['NJLDF-33'] = {"effect": "none", "reason": None,
 "input": I("a term T defined only in the scoped context of property p, used as @type at node level and inside p", cl('cases/NJLDF-33/in.jsonld').strip(), "cases/NJLDF-33/in.jsonld"),
 "impls": [
  impl("jsonld.js", "9.0.0", "T counts as a defined term only where the context is active: at top level it falls back to the vocabulary, inside p it is the scoped term.", L(j('NJLDF-33','jsonld.js'), 'example.org/T"', 'scoped#T', n=2), "A"),
  impl("PyLD", "3.3.0", "Same.", L(j('NJLDF-33','pyld'), 'example.org/T"', 'scoped#T', n=2), "A"),
  impl("Ruby json-ld", "3.3.2", "Same.", L(j('NJLDF-33','ruby-json-ld'), 'example.org/T"', 'scoped#T', n=2), "A"),
  impl("Titanium JSON-LD", "2.0.0", "Same.", L(j('NJLDF-33','titanium2'), 'example.org/T"', 'scoped#T', n=2).replace('\n', ' '), "A")],
 "follows_text": None, "difference": None,
 "summary": "All six processors read 'a term defined in the active context' in the same way as the algorithms, at each point using only the context that is active there, so the undefined phrase causes no visible difference."}

# ---------- NJLDF-34
R['NJLDF-34'] = {"effect": "uniform", "reason": None,
 "input": I("an id map whose entries have @id values that are not (and that are) equivalent to the map key, plus a type map and a property-based index map with string values", cl('cases/NJLDF-34b/in.jsonld').strip(), "cases/NJLDF-34a-d"),
 "impls": [
  impl("jsonld.js", "9.0.0", "Accepts a value whose @id differs from its key (keeps the value's @id b), and turns strings in type maps and index maps into node references.", L(j('NJLDF-34b','jsonld.js'), '/b"', n=1), "A"),
  impl("PyLD", "3.3.0", "Same.", L(j('NJLDF-34b','pyld'), '/b"', n=1), "A"),
  impl("Ruby json-ld", "3.3.2", "Same.", L(j('NJLDF-34b','ruby-json-ld'), '/b"', n=1), "A"),
  impl("Rust json-ld", "0.23.0", "Same.", L(j('NJLDF-34b','rust-json-ld'), '/b"', n=1), "A"),
  impl("Titanium JSON-LD", "1.7.0", "Same.", L(j('NJLDF-34b','titanium'), '/b"', n=1), "A"),
  impl("Titanium JSON-LD", "2.0.0", "Same.", L(j('NJLDF-34b','titanium2'), '/b"', n=1), "A")],
 "follows_text": None, "difference": None,
 "summary": "No processor checks that an id-map value's @id is equivalent to the key (all keep the value's own @id), and all treat strings in type maps and property-based index maps as node references; the undefined phrases are filled in the same way everywhere."}

os.makedirs(os.path.dirname('$DATA/lean-semantic-web-site/defectdata/tests/b6.json'), exist_ok=True)
json.dump(R, open('$DATA/lean-semantic-web-site/defectdata/tests/b6.json', 'w'), ensure_ascii=False, indent=1)
print(len(R), sorted(R))
