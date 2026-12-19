# c12 commands (work dir = this directory; HOME=$PWD/home, TMPDIR=$PWD/tmp)
Tool installs reused read-only from earlier rounds: ShEx.js 1.0.0-alpha.33 and rudof 0.3.45 (newdefects/shex), jsonld.js 9.0.0, PyLD 3.3.0, rdflib 7.6.0, Ruby json-ld 3.3.2 (newdefects/jsonld), nanopub-py 2.3.0 (newdefects/new-data/venv-np), roc-validator 0.14.0 and rocrate 0.17.0 (newdefects/new-data/venv-rc), ROBOT 1.9.11 (owl-structural/wild/jars).
New installs in tools/: python venv with yaml-ld 1.1.22 + PyLD 2.0.4 (pip install yaml-ld; pip install "pyld<3"); Ruby gem yaml-ld 0.0.3 (GEM_HOME=tools/gem); Maven jars via coursier (COURSIER_CACHE=tools/cs): net.trustyuri:trustyuri:1.24.1 (tools/cp.line), org.nanopub:nanopub:1.109.0 (tools/cpn.line), net.sourceforge.owlapi:owlapi-distribution:5.5.1 (tools/cp5.line).
RO-Crate runs: https_proxy etc. pointed at a dead local port so nothing leaves the machine; the context URL was replaced by the saved context document (scripts/inline_ctx.py), which makes the validator's check 4.2 fail in every crate (unrelated).

## FHIR RDF (O15, O16, O18)  shapes extracted verbatim from fhir.shex with scripts/reduce.py (other referenced shapes become empty stubs; Base/ResourceBase are stand-ins because the schema's Base.shex is not retrievable)
    python3 scripts/reduce.py cases/fhir/fhir.shex cases/fhir/obs.shex Observation Coding CodeableConcept Quantity code uri string decimal id Meta OneOrMore_Coding Element
    python3 scripts/reduce.py cases/fhir/fhir.shex cases/fhir/patient.shex Patient Patient.link OneOrMore_Patient.link Reference Meta
    python3 scripts/reduce.py cases/fhir/fhir.shex cases/fhir/mod.shex MedicationRequest Observation Extension OneOrMore_Extension boolean uri code Quantity decimal string id Meta CodeableConcept Coding OneOrMore_Coding
    scripts/shex.sh <schema> <data.ttl> <node> <shape> <outname>      # ShEx.js and rudof; see outputs/O15.*, O16.*, O18.*
    # O16 extra: rdflib SPARQL over cases/O16-B-element-link.ttl -> outputs/O16.rdflib-sparql.txt
## JSON-LD extras
    scripts/yamlld.rb <file> (ruby, GEM_HOME=tools/gem), tools/venv/bin/python scripts/yamlld.py <file>     # O1, O2 (cases/yaml)
    scripts/nqall.sh cases/stream/<file> <O7|O8>                                                         # jsonld.js, PyLD, Ruby json-ld, rdflib -> sorted N-Quads
## Nanopublications / trusty URIs
    java -cp java:$(cat tools/cpn.line) NpCheck cases/np/*.trig ; python scripts/npcheck.py <trig>     # O2, O4
    java -cp java:$(cat tools/cp5.line) Prof cases/owl/*.ttl ; robot validate-profile --profile DL      # O3
    java -cp java:$(cat tools/cp.line) ChkAll <testsuite files> ; Fa cases/fa/empty.* ; Probe           # O10, O12, O14
    python -m nanopub.trustyuri.CheckFile <file> ; python scripts/probe_py.py
    java -cp $(cat tools/cp.line) net.trustyuri.Run TransformRdf work-ta/self-dt.trig http://example.org/r1/   # O14
## RO-Crate
    scripts/roc.sh cases/rc/<crate> outputs/RO-CRATE-<id>.roc-validator.txt ; python scripts/rocpy*.py <crates>
    python3 json.loads / node JSON.parse on cases/rc/O8-as-printed/block.txt                              # O8
