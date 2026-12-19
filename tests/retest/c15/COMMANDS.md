# Commands, batch c15 (work dir = this directory; HOME=$W/home, TMPDIR=$W/tmp for every command)

W = .
WOT = <work>/newdefects/new-data/wot/node_modules    (node-wot td-tools 0.9.0, core 0.9.2; reused read-only)
PYV = <work>/newdefects/new-data/venv                  (python-jsonschema 4.26.0, rdflib, pyshacl 0.40.2; reused read-only)
RCV = <work>/newdefects/new-data/venv-rc               (rdflib 7.6.0, roc-validator 0.14.0, rocrate 0.17.0; reused read-only)
Cases = cases/ ; cases/node_modules is a symlink to the ajv 8.20.0 install of the earlier round.

## Installs done in this round (all below $W)
    cd $W/coap  && npm install @node-wot/binding-coap@0.9.2 @node-wot/core@0.9.2 @node-wot/td-tools@0.9.0     # coap 1.6.0
    cd $W/jsonld && npm install jsonld                                                                      # jsonld.js 9.0.0
    $W/stjava: shapetrees-java v0.9.11 source from GitHub (janeirodigital/shapetrees-java), Maven 3.9.9 binary;
      built with:  mvn -Djacoco.skip=true -Dlombok.version=1.18.34 -Dmaven.repo.local=$W/stjava/m2 -pl shapetrees-java-core,shapetrees-java-client-okhttp package -Dtest=ProbeTest ...
      (lombok version raised and jacoco switched off only because the project's pinned versions do not run on JDK 21; library code untouched.
       The three probe test classes cases/shapetrees-java-probes/Probe*Test.java were added to the okhttp module's test folder.)

## WoT Thing Models (node-wot td-tools ThingModelHelpers.getPartialTDs; resolver serves local files for the example.com URIs)
    export NODE_PATH=$WOT
    node cases/tm-run.cjs cases/ex64.tm.json cases/ex64.map.json                                  > outputs/WOT-TD-O19.node-wot.txt
    node cases/tm-run.cjs cases/o20.tm.json cases/o20.map.json                                    > outputs/WOT-TD-O20.node-wot.txt
    node cases/tm-run.cjs cases/ex58.json http://example.com/BasicOnOffTM=cases/ex53.json http://example.com/LampTM.tm.jsonld=cases/ex3.json http://example.com/LampWithDimmingTM.tm.jsonld=cases/ex54.json   # + ex58-tm-extends.json -> outputs/WOT-TD-O14.node-wot.txt
    node cases/tm-run.cjs cases/ex66.json http://example.com/SmartControlLampTM=cases/ex54.json http://example.com/BasicOnOffTM=cases/ex53.json   > outputs/WOT-TD-O15.node-wot.txt  (= O16)
    node cases/tm-run.cjs cases/o24.tm.json  ;  node cases/tm-run.cjs cases/o25.tm-with-binding.json ; ... o25.tm-without-binding.json
    $PYV/bin/python cases/jsv.py cases/tm-schema.json cases/o25.*.json cases/o24.tm.json          # TM JSON Schema shipped with wot-thing-model-types
## WoT Thing Descriptions
    node cases/o13-run.cjs cases/o13.td.json                                                       # O13
    node cases/o11-ct.cjs ; $PYV/bin/python cases/o11-py.py ; jsv.py + ajv-validate.mjs on cases/o11.td.json   # O11
    NODE_PATH=$W/coap/node_modules node cases/o21-coap.cjs <random port>                           # O21 (local CoAP server, UDP port from 20000-40000)
    DATA=$W/cases $PYV/bin/python -W ignore cases/wot-validate.py cases/o22.td.json ; ajv-validate.mjs ; parseTD   # O22, O26 (o26, o26b)
## RO-Crate
    $RCV/bin/python cases/rc-rdflib.py cases/rc-contentURL-inlinectx.json cases/rc-contentUrl-inlinectx.json
    NODE_PATH=$W/jsonld/node_modules node cases/rc-jsonld.cjs <same two files>
    $RCV/bin/rocrate-validator validate --skip-availability-check --no-paging --output-format json --output-file X.json cases/rc-contentURL   # and rc-contentUrl
    $RCV/bin/python cases/rc-rocratepy.py cases/rc-contentURL cases/rc-contentUrl
## Shape Trees (shapetrees-java 0.9.11 against a local OkHttp MockWebServer, fixtures of the project's own test suite)
    Probe1: plant DataRepositoryTree on /data/ ; Probe2: plant ProjectCollectionTree on /data/projects/ (hierarchy project-1/milestone-3) ; Probe3: POST into containers whose tree has empty / non-empty st:contains
    mvn ... -Dtest=ProbeTest | Probe2Test | Probe3Test ; logs in stjava/probe*.log, extracts in outputs/SHAPE-TREES-X*.txt
No server was left running; the maven builds ran in the foreground.
