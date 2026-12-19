# Commands for batch c8 (work dir = this directory; DATA = <work>)
Tools (all reused read-only from earlier rounds unless noted): Jena ARQ/qparse 3.13.1 (`$DATA/newdefects/owl-core/jena/apache-jena-3.13.1/bin`),
rdflib 7.6.0 + owlrl 7.6.2 (`$DATA/newdefects/ext-vocab/venv/bin/python -I`), OWL API 4.5.29 with HermiT 1.4.5.456, JFact 4.0.4, ELK 0.6.0 (`$DATA/vocabularies/wild/jars/robot.jar`, JDK 21),
pySHACL 0.40.2 (`$DATA/shacl/venv`), JSON-LD: jsonld.js 9.0.0, PyLD 3.3.0, Ruby json-ld 3.3.2, Titanium 1.7.0 (`$DATA/newdefects/jsonld`), odrl-evaluator 0.6.0 (npm, installed in tools/odrl).
Specification texts converted to txt/ (HTML tags stripped) from `$DATA/full/{odrl-semantics,ontolex,prov-dc}/src`.
- ODRL-SEMANTICS-O16: `bash <work>/tests/jsonld/runners/runall.sh cases/ODRL-O16-as-printed cases/ODRL-O16-repaired` (toRdf of the request B11; contexts served from local files) -> outputs/ODRL-SEMANTICS-O16*.txt
- ODRL-SEMANTICS-O17: grep in the rule file of odrl-evaluator 0.6.0 -> outputs/ODRL-SEMANTICS-O17.odrl-evaluator.txt
- ONTOLEX-O6, O9, O10, O14, O16, O17, O18: `bash run_ent.sh <hermit|jfact|elk> <ontology files> -- <checks>` (Ent.java of the earlier round); core ontology = cases/ontolex-core.owl; the synsem/decomp axioms used are written into the case files from the specification text
- ONTOLEX-O11: `arq --data cases/empty.nt --query cases/ONTOLEX-O11.rq` and the same query in rdflib
- ONTOLEX-O12: `arq --data cases/ONTOLEX-O12-listing.ttl --query cases/ONTOLEX-O12-count.rq` (and -count2) and `len(Graph)` in rdflib
- ONTOLEX-O13: `bash run_ent.sh hermit|jfact cases/lime-saved.rdf cases/ONTOLEX-O13.ttl -- consistent unsat`; `arq` on cases/ONTOLEX-O13.rq
- ONTOLEX-O18 additionally: `pyshacl -s cases/ONTOLEX-O18-shape.ttl -f human cases/ONTOLEX-O18.ttl`
- PROV-DC-O1/O13: `python -I cases/PROV-DC-O1-count.py` (from this directory)
- PROV-DC-O5: `arq --data cases/PROV-DC-O5-data*.ttl --query cases/PROV-DC-O5-replaces-punct-fixed.rq --results=NT`, same in rdflib
- PROV-DC-O7: `python -I cases/PROV-DC-extract.py` (cuts the 13 printed CONSTRUCT queries out of the text), then `qparse --query` and rdflib `prepareQuery` on each
- PROV-DC-O11: `arq --data cases/prov-dc-ttl.ttl --query cases/PROV-DC-O11.rq`; rdflib + owlrl RDFS closure
- PROV-DC-O12: `arq --data cases/PROV-DC-O12.ttl --query cases/PROV-DC-O12.rq --results=NT`, same in rdflib
