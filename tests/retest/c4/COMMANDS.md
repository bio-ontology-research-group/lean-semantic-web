# c4 commands (work dir = this directory; installs under tools/, run from here)
- LWS servers: lwsd 0.0.7 (github linkedwebstorage/lwsd tarball, npm i, `node index.js --no-auth -p 3126 -r lwsdata`); ebremer lws-server 1.0.0 (github tarball, mvn package with JDK 25, `java -Dlws.dev.open=true -Dlws.base-uri=http://localhost:8080 -jar target/lws-server.jar`). Requests: curl, see outputs/LWS-O6/O7/O9.*.txt
- LWS-O8: cases/o8/rawserver.py serves cases/o8/get-response.raw; clients cases/o8/client.{py,mjs,go} and curl; cases/o8/rawpost.py sends the 8.2 POST to both servers
- JSON-LD (LWS-O6/O7/O14, SOLID-AUTH-O19): bash <work>/tests/jsonld/runners/runall.sh cases/jsonld/<case> with DATA=<work> (jsonld.js 9.0.0, PyLD 3.3.0, rdflib 7.6.0, Ruby json-ld 3.3.2, Titanium 1.7.0); LWS context taken from ebremer lws-server resources
- LWS-O15: tools/venv (PyJWT, python-jose, jwcrypto), tools/npm (jose, jsonwebtoken), tools/gems (ruby jwt); cases/o15/make.py then v.mjs v.js v.py v2.py v.rb
- ACP: Community Solid Server 7.3.1 from <work>/newdefects/new-web/css (read-only) with css/config-acp-debug.json (file-acp + debug WebID header), cases/acpcss/run.sh; cases/acp/lib.mjs for @solid/access-control-policy 1.0.0
- Turtle: cases/ttl/{rdflibcheck.py,n3check.cjs}, rapper -i turtle
- WAC (SOLID-AUTH-O22): css/config-wac-debug.json on port 3125; Client ID tests (SOLID-AUTH-O18/O17): cases/o18/serve.py + curl against /.oidc/auth
- build.py assembles the result JSON
