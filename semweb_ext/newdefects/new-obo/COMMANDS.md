# Commands (group new-obo)

DATA = <data> (paths shortened). Scratch and installs: $DATA/semweb-audit-scratch/newdefects/new-obo/ (venv with fastobo 0.14.2, pronto 2.7.4, sssom 0.4.23, obographs 0.1.0, jsonschema 4.26.0).
ROBOT 1.9.11 = $DATA/semweb-audit-scratch/vocabularies/wild/jars/robot.jar, java -Xmx2g.

    python3 -m venv venv && venv/bin/pip install fastobo pronto sssom obographs

OBO format (NOBO-1 to NOBO-13; outputs are filtered lines of the ROBOT result):

    java -Xmx2g -jar robot.jar convert -i cases/<name>.obo -f ofn -o <scratch>/<name>.ofn
    venv/bin/python -I cases/obo_parse.py cases/<name>.obo          # fastobo and pronto
    java -Xmx2g -jar robot.jar validate-profile --profile DL -i cases/metadata_typing_literal.ofn -o outputs/NOBO-13.robot-profile.txt

OBO Graphs (NOBO-14, NOBO-15):

    venv/bin/python -I cases/og_check.py <schema>/obographs-schema.json cases/readme_subj.json cases/schema_sub.json
    venv/bin/python -I cases/og_lda.py <schema>/obographs-schema.json cases/lda_in_graph.json cases/lda_in_meta.json

SSSOM (NOBO-16 to NOBO-19):

    venv/bin/sssom validate cases/{legacy_logical,converted_logical,reasoning}.sssom.tsv
    python3 -I cases/fnv.py
    venv/bin/sssom convert cases/negated.sssom.tsv -O owl -o outputs/NOBO-19.sssom-py.owl.ttl
    java -Xmx2g -jar robot.jar convert -i outputs/NOBO-19.sssom-py.owl.ttl -f ofn -o <scratch>/negated.ofn

Do not run cases/imp_ok.obo through pronto or ROBOT: both try to download the imported ontology.
