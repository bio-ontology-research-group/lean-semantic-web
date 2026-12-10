import json, urllib.request, urllib.parse, time
P="PREFIX dbr: <http://dbpedia.org/resource/> PREFIX dbo: <http://dbpedia.org/ontology/> PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#>\n"
Q={
"W2c_control_nodata":"SELECT (1 AS ?x) WHERE { VALUES ?z { 1 } } VALUES ?y { 2 }",
"W2_values_vs_as_nonempty":"SELECT (1 AS ?x) WHERE { VALUES ?z { 1 } } VALUES ?x { 2 }",
"W4_nps":"SELECT * WHERE { dbr:Berlin !dbo:nonexistent dbr:Germany } LIMIT 5",
"W4b_nps_var":"SELECT * WHERE { VALUES ?a { dbr:Berlin } ?a !(rdfs:label|dbo:abstract) ?b } LIMIT 2",
"W5c_bnode":"SELECT ?x WHERE { { SELECT (BNODE() AS ?x) WHERE { } } FILTER EXISTS { ?x rdfs:label ?o } }",
"W6_exists_minus":"SELECT ?x WHERE { VALUES ?x { dbr:Berlin } FILTER EXISTS { ?x dbo:country dbr:Germany MINUS { ?x dbo:country dbr:Germany } } }",
"W6_control_exists":"SELECT ?x WHERE { VALUES ?x { dbr:Berlin } FILTER EXISTS { ?x dbo:country dbr:Germany } }",
"W8_count_empty":"SELECT (COUNT(*) AS ?c) WHERE { dbr:Berlin dbo:country dbr:France }",
"W8c_groupby_empty_novalues":"SELECT ?s (COUNT(*) AS ?c) WHERE { ?s dbo:country dbr:Nowhereland_zzz } GROUP BY ?s",
}
for k,q in Q.items():
    req=urllib.request.Request("https://dbpedia.org/sparql",data=urllib.parse.urlencode({"query":P+q}).encode(),headers={"Accept":"application/sparql-results+json","User-Agent":"sparql-conformance-probe/0.1 (research test, read-only)"})
    try:
        d=json.load(urllib.request.urlopen(req,timeout=60))
        rows=[{v:(b[v]["value"] if b[v]["type"]!="bnode" else "_:bnode")[:60] for v in b} for b in d["results"]["bindings"]]
        print(k,json.dumps(rows))
    except Exception as e: print(k,"ERROR",str(e)[:120])
    time.sleep(8)
