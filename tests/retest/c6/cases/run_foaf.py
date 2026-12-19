import sys, re, rdflib
from rdflib import RDFS, Namespace
g = rdflib.Graph(); g.parse(sys.argv[1], format="xml")
print("rdflib", rdflib.__version__, "triples", len(g))
lit = sorted(str(s) for s in g.subjects(RDFS.range, RDFS.Literal))
print("properties with rdfs:range rdfs:Literal:", len(lit))
html = open(sys.argv[2], encoding="utf-8").read()
# split into per-term sections: each term has <div class="specterm" id="term_xxx">
secs = re.split(r'<div class="specterm [^"]*" id="term_', html)[1:]
print("term sections in HTML:", len(secs))
shown = 0; missing = []
for uri in lit:
    name = uri.rsplit("/",1)[1]
    sec = next((s for s in secs if re.match(r'%s"' % re.escape(name), s)), None)
    if sec is None: missing.append(name+"(no section)"); continue
    has_range = '<th>Range:</th>' in sec
    if has_range: shown += 1
    else: missing.append(name)
print("of these, HTML section shows a Range row:", shown)
print("HTML shows no Range row for", len(missing), ":", ", ".join(missing))

# control: properties with an object range
objr = [str(s) for s,o in g.subject_objects(RDFS.range) if o != RDFS.Literal and str(s).startswith("http://xmlns.com/foaf/0.1/")]
ok = 0
for uri in set(objr):
    name = uri.rsplit("/",1)[1]
    sec = next((s for s in secs if re.match(r'%s"' % re.escape(name), s)), None)
    if sec is not None and '<th>Range:</th>' in sec: ok += 1
print("control: of", len(set(objr)), "properties with a non-Literal range, HTML shows a Range row for", ok)
