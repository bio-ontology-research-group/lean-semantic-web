# Commands for group new-web (prefix NWX)
`$DATA` = the data disk root of the audit machine. Installs: `$DATA/semweb-audit-scratch/newdefects/new-web/` (npm dirs npm, css, ldes, ap, comunica; downloaded current spec copies in cur/).
Set before npm: `export TMPDIR=$DATA/semweb-audit-scratch/newdefects/new-web/tmp npm_config_cache=$TMPDIR/npmcache`

## NWX-13 (ACP)
    cd npm && npm i @solid/access-control-policy wac-allow n3     # 1.0.0, 1.0.0
    cp cases/nwx-13-acp.mjs npm/t.mjs && (cd npm && node t.mjs)  > outputs/NWX-13.access-control-policy.txt
## NWX-14 (WAC-Allow)
    cp cases/nwx-14-wac-allow.cjs npm/t.cjs && (cd npm && node t.cjs) > outputs/NWX-14.wac-allow.txt
## NWX-15, NWX-16 (Community Solid Server 7.3.1)
    cd css && npm i @solid/community-server@7.3.1
    cp cases/nwx-16-root.acl.ttl css/data/.acl          # public Read Write Append Control
    node node_modules/.bin/community-solid-server -c @css:config/file.json -f ./data -p 3123 -l warn &   # stopped by kill afterwards
    NWX-15: PUT /t.ttl (turtle), then curl -X PATCH -H 'Content-Type: text/n3' --data-binary @cases/nwx-15-n3patch-bnode.n3 http://localhost:3123/t.ttl ; same with nwx-15-n3patch-plain.n3; PUT /u.ttl '[ <http://example.org/p> "1" ] .' then PATCH nwx-15-n3patch-bound-bnode.n3
    NWX-16: curl -X PUT -H 'Content-Type: text/turtle' --data-binary @cases/nwx-16-root-acl-nocontrol.ttl http://localhost:3123/.acl ; then GET and PUT /.acl
    (raw output in outputs/NWX-15.css.txt and outputs/NWX-16.css.txt)
## NWX-19 (ldes-client)
    cd ldes && npm i ldes-client@0.6.2 node@22      # ldes-client needs node >= 22.15 (zstd); node 20 fails
    PORT=18791 node_modules/node/bin/node cases/nwx-19-ldes-server.mjs &
    node_modules/node/bin/node node_modules/ldes-client/dist/bin/cli.js http://localhost:18791/overview     # and /stream as control
## NWX-4 (JSON-LD null)
    node cases/nwx-4-5-6-jsonld-as2.cjs $DATA/semweb-audit-scratch/newdefects/jsonld/node/node_modules/jsonld $DATA/semweb-audit-scratch/full/activity-streams/src/context.jsonld   (jsonld 9.0.0; only the first case is used as evidence)
## NWX-1..4 source reads
    npm pack activitypub-express (4.4.2); files package/net/activity.js, package/pub/activity.js, package/store/index.js; extracts in outputs/NWX-{1,2,3,4}.activitypub-express-source.txt
    curl https://docs.rs/crate/acp/latest/source/src/engine.rs (acp 0.1.0), read only
## NWX-17, 18
    grep over ldes-client 0.6.2 dist and @comunica/actor-extract-links-tree 0.8.0 lib: outputs/NWX-17.grep.txt, NWX-18.grep.txt
## NWX-22
    curl -sIL -H 'Accept: text/turtle' http://www.w3.org/ns/dx/conneg/altr  (and connegp/altr): outputs/NWX-22.curl.txt
## Current versions of the specifications
    curl -sL https://www.w3.org/TR/lws10-core/ (and lws10-authn-ssi-cid, lws10-authn-openid, cid-1.0, dx-prof-conneg, websub, ldpatch, activitypub, activitystreams-core), https://solidproject.org/TR/{wac,protocol,acp}, https://treecg.github.io/specification/, https://semiceu.github.io/LinkedDataEventStreams/releases/1.0.0/index.html
