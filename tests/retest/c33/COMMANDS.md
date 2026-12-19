# Commands, batch c33

Work dir: <work> = semweb-audit-scratch/retest/c33. All runs with HOME=<work>/home, TMPDIR=<work>/tmp, Java -Xmx2g -Djava.io.tmpdir=$TMPDIR, no network use except package downloads.

Tools: jsonschema 4.26.0, obographs (Python) 0.1.0, fastobo 0.14.2, pronto 2.7.4, sssom-py 0.4.23 (venv from the earlier new-obo round, read-only);
fastjsonschema 2.22.3 (pip, venv <work>/venv); ajv 8.20.0 and ajv-draft-04 1.0.0 (npm, <work>/npm); ROBOT 1.9.11 (robot.jar from vocabularies/wild/jars);
sssom-java 1.13.2 (sssom-cli.jar from retest/b12/tools, run with its jdk25).

    python3 -m venv venv && venv/bin/pip install fastjsonschema ; (cd npm && npm install ajv ajv-formats ajv-draft-04)
    S=<scratch>/full/obo-graphs/src/schema/obographs-schema.json ; VP=<scratch>/newdefects/new-obo/venv/bin ; R=robot.jar ; SJ="jdk25/bin/java -Xmx2g -jar sssom-cli.jar"

OBO Graphs (OBO-GRAPHS-O13, -O14, SSSOM-O17, SSSOM-O18):

    $VP/python -I cases/chk.py $S cases/OBO-GRAPHS-O13.node_version.json cases/OBO-GRAPHS-O13.badtype.json cases/OBO-GRAPHS-O14.empty_edge.json cases/OBO-GRAPHS-O14.bad_meta.json     # jsonschema Draft4/7/2020-12
    venv/bin/python -I cases/chk_fastjs.py $S <same files>
    (cd npm && NODE_PATH=$PWD/node_modules node ../cases/chk_ajv.js $S <same files>)           # ajv draft-07 and draft-04
    $VP/python -I cases/og_py.py <same files>                                                  # obographs-py
    java -Xmx2g -jar $R convert -i cases/OBO-GRAPHS-O13.ver.ofn -f json -o outputs/OBO-GRAPHS-O13.robot.json
    java -Xmx2g -jar $R convert -i cases/OBO-GRAPHS-O15.axioms.ofn -f json -o outputs/OBO-GRAPHS-O15.robot.json   (also used for SSSOM-O17)
    java -Xmx2g -jar $R convert -i cases/OBOG-X1.universal.ofn -f json -o outputs/OBOG-X1.robot.json
    $VP/python -I cases/og_fields.py ; same chk/og_py scripts on cases/SSSOM-O17.*.json and cases/SSSOM-O18.readme_subj.json ; $VP/python -I cases/og_lda2.py cases/SSSOM-O17.*.json

OBO format (OBOF-X1):

    java -Xmx2g -jar $R convert -i cases/OBOF-X1.hassub.obo -f ofn -o outputs/OBOF-X1.robot.hassub.ofn   (and OBOF-X1.is_a.obo)
    $VP/python -I cases/obo_x1.py cases/OBOF-X1.hassub.obo cases/OBOF-X1.is_a.obo

SSSOM (all with stdin from /dev/null, timeout 90-120 s):

    $VP/sssom convert cases/SSSOM-O1.set.sssom.tsv -O tsv --propagate --no-condense -o outputs/SSSOM-O1.sssom-py.tsv
    $SJ --no-condensation --propagation -f tsv -o outputs/SSSOM-O1.sssom-java.tsv cases/SSSOM-O1.set.sssom.tsv
    $VP/sssom convert cases/SSSOM-O3.<variant>.sssom.tsv -O tsv --no-condense -o ... ;  $SJ [--accept-extra-metadata=DEFINED --write-extra-metadata=DEFINED] -f tsv -o ... <same>
    $VP/sssom convert cases/SSSOM-O7.conf.sssom.tsv -O tsv --no-condense -o outputs/SSSOM-O7.sssom-py.tsv ; $SJ --no-condensation -f tsv -o outputs/SSSOM-O7.sssom-java.tsv cases/SSSOM-O7.conf.sssom.tsv
    $VP/sssom validate|convert cases/SSSOM-O10.verbatim.sssom.tsv ; $SJ -f tsv -o ... cases/SSSOM-O10.verbatim.sssom.tsv   (example copied from the HTML page, runs of spaces)
    $VP/sssom convert cases/SSSOM-O12.spec_example.sssom.tsv -O ttl --no-condense -o outputs/SSSOM-O12.sssom-py.ttl ; $SJ --accept-extra-metadata=DEFINED --write-extra-metadata=DEFINED -f ttl -o outputs/SSSOM-O12.sssom-java.ttl <same> ; $SJ ... -f tsv -o outputs/SSSOM-O12.sssom-java.back.tsv cases/SSSOM-O12.spec_example.ttl
    $VP/sssom invert cases/SSSOM-O14.chain.sssom.tsv -o outputs/SSSOM-O14.sssom-py.invert.tsv
    $VP/sssom convert cases/SSSOM-O15.<case>.sssom.tsv -O tsv --condense -o ... ; $SJ --condensation -f tsv -o ... <same>
    $VP/sssom validate|convert cases/SSSOM-O16.<nover|v10|v11>_derived.sssom.tsv ; $SJ -f tsv -o ... <same> (also --lax, --assume-version=1.1)

Not run: SSSOM-X1 (heading typo only). Stopped: no background processes left running (one hung sssom-py run, pid 1523809, killed).
