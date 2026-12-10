# writes case files: cases/<id>.ttl, cases/<id>.rq
P="PREFIX : <http://e/>\n"
cases = {
"W1_bind_in_exists": (":a :p 2 .", P+"SELECT * WHERE { ?s :p ?x FILTER EXISTS { BIND(1 AS ?x) } }"),
"W2_values_vs_as": (":a :p 2 .", P+"SELECT (1 AS ?x) WHERE { } VALUES ?x { 2 }"),
"W3_bindscope7": (":s :p 1 . :s :q 5 .", P+"SELECT * WHERE { { :s :p ?o . :s :q ?o1 . } BIND((1+?o) AS ?o1) }"),
"W4_nps": (":a :p :b .", P+"SELECT * WHERE { :a !:q :b }"),
"W4b_nps_var": (":a :p :b .", P+"SELECT * WHERE { ?x !:q ?y }"),
"W5_exists_bnode": ("_:c :p :d . :e :q :b .", P+"SELECT ?x WHERE { ?x :p :d FILTER EXISTS { ?x :q :b } }"),
"W6_exists_minus": (":d :p :c .", P+"SELECT ?x WHERE { ?x :p :c FILTER EXISTS { ?x :p :c MINUS { ?x :p :c } } }"),
"W8_count_empty": ("", P+"SELECT (COUNT(*) AS ?c) WHERE { ?s ?p ?o }"),
"W8b_count_emptypattern": ("", P+"SELECT (COUNT(*) AS ?c) WHERE { }"),
"W9_nested_filter": (":a :p 1 . :a :q 2 .", P+"SELECT * WHERE { ?s :p ?v OPTIONAL { { ?s :q ?w FILTER(?v = 1) } } }"),
}
for k,(d,q) in cases.items():
    open(f"cases/{k}.ttl","w").write("@prefix : <http://e/> .\n"+d+"\n")
    open(f"cases/{k}.rq","w").write(q+"\n")
more = {
"W1b_not_exists_bind": (":a :p 2 .", P+"SELECT * WHERE { ?s :p ?x FILTER NOT EXISTS { BIND(1 AS ?x) } }"),
"W1c_bind_same_value": (":a :p 2 .", P+"SELECT * WHERE { ?s :p ?x FILTER EXISTS { BIND(2 AS ?x) } }"),
"W1d_bind_fresh_control": (":a :p 2 .", P+"SELECT * WHERE { ?s :p ?x FILTER EXISTS { BIND(?x+1 AS ?y) } }"),
"W2b_values_same_value": (":a :p 2 .", P+"SELECT (2 AS ?x) WHERE { } VALUES ?x { 2 }"),
"W2c_values_other_var_control": (":a :p 2 .", P+"SELECT (1 AS ?x) WHERE { } VALUES ?y { 2 }"),
"W3b_bind_fresh_control": (":s :p 1 . :s :q 5 .", P+"SELECT * WHERE { { :s :p ?o . :s :q ?o1 . } BIND((1+?o) AS ?o2) }"),
"W4c_nps_mixed": (":a :p :b . :c :r :a .", P+"SELECT * WHERE { ?x !(:q|^:r) ?y }"),
"W5b_not_exists_bnode": ("_:c :p :d . :e :q :b .", P+"SELECT ?x WHERE { ?x :p :d FILTER NOT EXISTS { ?x :q :b } }"),
"W5c_bnode_nodata": ("", P+"SELECT ?x WHERE { { SELECT (BNODE() AS ?x) WHERE { } } FILTER EXISTS { ?x ?p ?o } }"),
"W5d_bnode_data_any": ("_:c :p :d . :e :q :b .", P+"SELECT ?x WHERE { ?x :p :d FILTER EXISTS { ?x ?pp ?oo } }"),
"W8c_groupby_empty": ("", P+"SELECT ?s (COUNT(*) AS ?c) WHERE { ?s ?p ?o } GROUP BY ?s"),
"W8d_count_having": ("", P+"SELECT (COUNT(*) AS ?c) WHERE { ?s ?p ?o } HAVING (COUNT(*) = 0)"),
"W8e_sum_empty": ("", P+"SELECT (SUM(?o) AS ?c) (MAX(?o) AS ?m) WHERE { ?s ?p ?o }"),
"W8f_ask_having": (":a :p 1 .", P+"SELECT (COUNT(*) AS ?c) WHERE { ?s :nope ?o }"),
}
for k,(d,q) in more.items():
    open(f"cases/{k}.ttl","w").write("@prefix : <http://e/> .\n"+d+"\n")
    open(f"cases/{k}.rq","w").write(q+"\n")
more2 = {
"W6b_not_exists_minus_realistic": (":a :p 1 . :a :q 2 . :a :r 3 . :b :p 1 . :b :q 2 .", P+"SELECT ?x WHERE { ?x :p ?v FILTER NOT EXISTS { ?x :q ?w MINUS { ?x :r ?u } } }"),
}
for k,(d,q) in more2.items():
    open(f"cases/{k}.ttl","w").write("@prefix : <http://e/> .\n"+d+"\n")
    open(f"cases/{k}.rq","w").write(q+"\n")
