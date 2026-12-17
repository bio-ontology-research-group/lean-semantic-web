import rdflib
g=rdflib.Graph(); g.parse('nvx_void_52.ttl')
print("rdflib", rdflib.__version__)
q1="PREFIX void:<http://rdfs.org/ns/void#> SELECT ?container ?part WHERE { ?container void:subset ?part }"
for r in g.query(q1): print("container", r.container.split('/')[-1], "-> part", r.part.split('/')[-1])
q2="PREFIX void:<http://rdfs.org/ns/void#> SELECT ?d ?l WHERE { ?d void:subset ?l . ?l a void:Linkset }"
print("datasets that have a linkset as subset (4.4 meaning):", [(r.d.split('/')[-1], r.l.split('/')[-1]) for r in g.query(q2)])
q3="PREFIX void:<http://rdfs.org/ns/void#> SELECT ?l ?d WHERE { ?l a void:Linkset . ?l void:subset ?d . ?d a void:Dataset }"
print("linksets that contain a dataset (what 5.2 literally says):", [(r.l.split('/')[-1], r.d.split('/')[-1]) for r in g.query(q3)])
