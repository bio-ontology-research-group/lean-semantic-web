PREFIX : <http://e/>
INSERT { GRAPH :g1 { ?s :seenIn ?g } }
WHERE { GRAPH :g1 { GRAPH ?g { ?s :p ?o } } }
