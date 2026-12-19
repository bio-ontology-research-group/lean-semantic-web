# Commands, batch c1 (work dir: .)
Set before everything: `export TMPDIR=$PWD/tmp npm_config_cache=$PWD/tmp/npmcache PIP_CACHE_DIR=$PWD/tmp/pip`
## Python venv (venv/): rdflib 7.6.0, pyoxigraph 0.5.14, PyLD 3.3.0, pyldapi 4.2, connegp 0.2, jinja2
    python3 -m venv venv; . venv/bin/activate; pip install rdflib pyoxigraph pyld connegp pyldapi jinja2
## JSON-LD / AS2 (NWX-5, NWX-6, ACTIVITY-STREAMS-O1, ACTIVITY-PUB-O11): npm/ (activitystrea.ms 4.1.3, jsonld 9.0.0)
    CTX=<work>/full/activity-streams/src/context.jsonld
    NODE_PATH=$PWD/npm/node_modules node cases/jsonld_run.cjs $CTX cases/docs/<doc>.jsonld ...   > outputs/<id>.jsonld.js.txt
    python cases/jsonld_run.py $CTX cases/docs/<doc>.jsonld ...                                    > outputs/<id>.pyld.txt
    (cd npm && node t56.mjs)  # = cases/nwx5_6_as.mjs, activitystrea.ms                            > outputs/NWX-5-6.activitystrea.ms.txt
## NWX-7: ws/ (npm i @pubmahub/websub @sdxc/websub websub)   cd ws && node t7.mjs  (= cases/nwx7_t7.mjs)  > outputs/NWX-7.websub-libs.txt
## NWX-9: python cases/nwx9_equiv.py > outputs/NWX-9.rdflib+pyoxigraph.txt
## NWX-11, NWX-12: lwsd/ (npm i lwsd 0.0.7)  cd lwsd && rm -rf data && node t1112.mjs (= cases/nwx11_12_lwsd.mjs) > outputs/NWX-11-12.lwsd.txt
## NWX-18: python cases/nwx18_substr.py > outputs/NWX-18.rdflib+pyoxigraph.txt
## NWX-20/21/22: python cases/nwx20_pyldapi.py, nwx21_pyldapi.py, nwx22_pyldapi.py (harness pyldapi_harness.py) > outputs/NWX-2x.pyldapi.txt
## ActivityPub (ACTIVITY-PUB-O4,O5,O7,O8,O9,O10,O12,O13): apx/ (npm i activitypub-express 4.4.2 express mongodb-memory-server)
    mongod binary taken from mongodb-memory-server's cache, started by hand (the library's own launcher was flaky):
      apx/node_modules/.cache/mongodb-memory-server/mongod-x64-debian-8.3.16 --port 27117 --dbpath apx/mongo-data --bind_ip 127.0.0.1 --noauth &  (killed afterwards)
    cd apx && NODE_PATH=$PWD/node_modules node ../cases/ap_tests.cjs > ../outputs/AP.activitypub-express.raw.txt   (fixture ../cases/ap_server.cjs; sections split into outputs/ACTIVITY-PUB-O*.activitypub-express.txt)
## Fedify (ACTIVITY-PUB-O5, O13): fed/ (npm i @fedify/fedify 2.4.6 @fedify/vocab)  cd fed && node t5.mjs (= cases/fedify_inbox.mjs) > outputs/ACTIVITY-PUB-O5.fedify.txt (copy as O13)
## Result file: python3 build.py -> c1.json (copied to the out path)
