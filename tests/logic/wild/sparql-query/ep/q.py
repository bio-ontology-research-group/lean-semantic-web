# endpoint queries: self-contained, VALUES-based
P="PREFIX wd: <http://www.wikidata.org/entity/> PREFIX wdt: <http://www.wikidata.org/prop/direct/> PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#>\n"
Q={
"W1_bind_in_exists":"SELECT * WHERE { VALUES (?s ?x) { (1 2) } FILTER EXISTS { BIND(1 AS ?x) } }",
"W1b_not_exists_bind":"SELECT * WHERE { VALUES (?s ?x) { (1 2) } FILTER NOT EXISTS { BIND(1 AS ?x) } }",
"W1c_bind_same_value":"SELECT * WHERE { VALUES (?s ?x) { (1 2) } FILTER EXISTS { BIND(2 AS ?x) } }",
"W1d_bind_fresh_control":"SELECT * WHERE { VALUES (?s ?x) { (1 2) } FILTER EXISTS { BIND(?x+1 AS ?y) } }",
"W2_values_vs_as":"SELECT (1 AS ?x) WHERE { } VALUES ?x { 2 }",
"W2c_control":"SELECT (1 AS ?x) WHERE { } VALUES ?y { 2 }",
"W3_bindscope7":"SELECT * WHERE { { VALUES (?o ?o1) { (1 5) } } BIND((1+?o) AS ?o1) }",
"W4_nps":"SELECT * WHERE { wd:Q42 !wdt:P1 wd:Q5 }",
"W4b_nps_var":"SELECT * WHERE { VALUES ?a { wd:Q42 } ?a !(wdt:P31|wdt:P106|wdt:P21) ?b } LIMIT 3",
"W5c_bnode":"SELECT ?x WHERE { { SELECT (BNODE() AS ?x) WHERE { } } FILTER EXISTS { ?x rdfs:label ?o } }",
"W6_exists_minus":"SELECT ?x WHERE { VALUES ?x { wd:Q42 } FILTER EXISTS { ?x wdt:P31 wd:Q5 MINUS { ?x wdt:P31 wd:Q5 } } }",
"W8_count_empty":"SELECT (COUNT(*) AS ?c) WHERE { wd:Q42 wdt:P31 wd:Q1 }",
"W8b_count_emptypattern":"SELECT (COUNT(*) AS ?c) WHERE { }",
"W8c_groupby_empty":"SELECT ?s (COUNT(*) AS ?c) WHERE { VALUES ?s { wd:Q42 } ?s wdt:P31 wd:Q1 } GROUP BY ?s",
"W9_nested_filter":"SELECT * WHERE { VALUES ?v { 1 } OPTIONAL { { VALUES ?w { 2 } FILTER(?v = 1) } } }",
}
