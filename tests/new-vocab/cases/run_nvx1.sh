# NVX prov-dc: run from cases/ ; env PY, J set
: "${DATA:?set DATA to the scratch root}"
PY=${PY:-$DATA/newdefects/ext-vocab/venv/bin/python}
J=${J:-$DATA/newdefects/owl-core/jena/apache-jena-3.13.1}
for q in q_created_punct_fixed q_created_control_generatedAtTime; do
 echo "## rdflib $q"
 $PY -I -c "
import sys,rdflib
g=rdflib.Graph(); g.parse('ex1.ttl')
r=g.query(open('$q.rq').read())
o=rdflib.Graph(); [o.add(t) for t in r.graph]
print('prov:generatedAtTime triples:', len(list(o.triples((None,rdflib.URIRef('http://www.w3.org/ns/prov#generatedAtTime'),None)))))
print('prov:wasGeneratedAtTime triples:', len(list(o.triples((None,rdflib.URIRef('http://www.w3.org/ns/prov#wasGeneratedAtTime'),None)))))
print(o.serialize(format='nt'))
"
 echo "## arq $q"
 JAVA_TOOL_OPTIONS=-Xmx1g $J/bin/arq --data ex1.ttl --query $q.rq --results=NT 2>&1 | grep -v "Picked up"
done
