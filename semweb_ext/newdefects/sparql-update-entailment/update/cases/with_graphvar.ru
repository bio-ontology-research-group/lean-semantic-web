PREFIX : <http://e/>
WITH :g1
INSERT { ?s :seenIn ?g }
WHERE { GRAPH ?g { ?s :p ?o } }
