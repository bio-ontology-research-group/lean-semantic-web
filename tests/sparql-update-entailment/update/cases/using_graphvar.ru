PREFIX : <http://e/>
DELETE { GRAPH :g1 { ?s :nothing ?g } } INSERT { GRAPH :g1 { ?s :seenIn ?g } }
USING :g1
WHERE { GRAPH ?g { ?s :p ?o } }
