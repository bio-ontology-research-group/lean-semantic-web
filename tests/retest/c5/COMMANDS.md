# Commands, batch c5 (work dir = semweb-audit-scratch/retest/c5; TMPDIR=work/tmp)
Tools: Community Solid Server 7.3.1 (reused install newdefects/new-web/css), Node Solid Server solid-server 6.0.0 (npm in nss/),
ldes-client 0.6.2 (reused install newdefects/new-web/ldes, node 22.24), @treecg/actor-init-ldes-client 4.0.9 (npm in old/),
pyshacl 0.40.2 / rdflib 7.6.0 / owlrl 7.6.2 (venv/), rdf-validate-shacl 0.7.0 (shaclnpm/), ldf-server 2.2.5 (tpf/),
@comunica/query-sparql 5.6.0 + ldf-client 2.0.5 (cq/).
## CSS (WAC tests O1,O2,O3,O9,O11,O13)
    cd newdefects/new-web/css && node node_modules/.bin/community-solid-server -c cases/css-wac-config.json -f css-data -p 3155 -l warn   # config = file.json with debug-auth-header (Authorization: WebID <uri>)
    bash run-o1.sh | run-o2.sh | run-o3.sh | run-o9.sh | run-o11.sh   (helpers cases/wac/lib.sh); GET container with Accept: text/turtle for O13
## NSS (same tests; one server run per user, --force-user)
    nss/start.sh <webid>   (https 8443, self-signed cert, --webid --auth tls --force-user); nss-setup.sh as admin; nss-user.sh <user> for alice, bob, anonymous (no --force-user), admin (last: deletes)
    note: the npm package lacks default-templates/server/.acl (dotfile not packaged); I added it in nss/node_modules/solid-server/default-templates/server/.acl
## TREE/LDES
    PORT=3157 node22 cases/tree/server.mjs cases/tree     # static server
    ldes-client: node22 .../ldes-client/dist/bin/cli.js [--format n-quads] [-t TZ] [--after/--before ...] http://localhost:3157/<case>
    old client:  node old/node_modules/.bin/actor-init-ldes-client --disableSynchronization true --mimeType text/turtle|application/n-quads --loggingLevel error <url>
    cases: s1 (two views), s2 (two collections), s3, s4 (both patterns), g1/g2 (named graphs), sh0/sh1/sh2 (tree:shape), t1 (time zones; TZ=... env)
    O4: venv/bin/python cases/shacl/pyshacl-run.py data shapes ; shaclnpm/run.mjs data shapes
    O8: node cases/tree/o8-run.cjs $PWD cases/tree/o8-tiles.ttl ; O9: venv/bin/python cases/tree/o9-run.py
    O16: ldf-server cases/tpf/config.json 3156 1 ; node22 cq/node_modules/@comunica/query-sparql/bin/query.js http://localhost:3156/data 'SELECT * WHERE { ?s ?p ?s }' ; cq/node_modules/.bin/ldf-client ...
    O13/O14: grep of the installs (outputs/TREE-LDES-O13.grep.txt)
