# Commands, batch c2 (work dir = this directory)
Venv `v` (python3.12): rdflib 7.6.0, PyLD 3.3.0, owlrl, owlready2 0.51 (bundles HermiT), html5lib 1.1, lxml 6.2.1, beautifulsoup4 4.15.0, requests, flask 3.1.3, werkzeug 3.1.9, httpx, pyshacl.
Node (`node/`, node 20.19; node 22.24 from earlier install at ../newdefects/new-web/ldes/node_modules/node/bin/node for the ES-module library): jsonld 9.0.0, activitystrea.ms 4.1.3, parse5 8.1.1, http-link-header, parse-link-header, n3.
Apache Jena arq 6.3.0 (earlier install, read-only) at ../sparql-query/wild/jena/apache-jena-6.3.0.
The Activity Streams context is served from the saved copy ../full/activity-streams/src/context.jsonld (no network).
## ACTIVITY-STREAMS-O4..O13
    (cd node; node nq.cjs ../cases/X.json)                      # jsonld.js -> N-Quads
    v/bin/python run_rdflib_as.py cases/X.json                  # PyLD -> N-Quads -> rdflib
    (cd node; $N22 as2lib.mjs|as2coll.mjs|as2name.mjs|as2former.mjs ...)   # activitystrea.ms
    v/bin/python run_reason.py cases/X.json rdfs|owlrl          # owlrl closure of owl.ttl + data
    v/bin/python run_hermit.py cases/X.json hermit              # HermiT via owlready2 (owl.ttl minus owl:imports and xsd:duration/rdf:langString triples)
    v/bin/python o8_check.py ; arq --data owl.ttl --query cases/as-o8.rq
    v/bin/python o13.py ; (cd node; node o13.cjs)
