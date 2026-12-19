# Commands, batch c3 (work dir: .; TMPDIR=$PWD/tmp)

## Tools installed (all under this directory)
- LD Patch: `ldpatch` 0.9 (PyPI, Python; Pierre-Antoine Champin) in `venv` (python 3.10, rdflib 4.2.0, pyparsing 3.3.4).
  The sdist is Python 2 code converted with 2to3 at install time. Install: `python3.10 -m venv venv; venv/bin/pip install "setuptools<58" wheel;
  venv/bin/pip install --no-build-isolation ldpatch; venv/bin/python -m lib2to3 -w -n venv/lib/python3.10/site-packages/ldpatch/*.py`
  plus three one-line Python 3 repairs in the installed copy (`type(txt) is bytes` in syntax.py, `str(ex)` instead of `ex.message` in syntax.py and processor.py). Runner: `run_ldp.py <data.ttl> <patch>`, `run_ldp2.py`.
- LD Patch: Ruby gem `ld-patch` 3.3.1 (Gregg Kellogg) with rdf 3.3.4, rdf-turtle 3.3.1, ebnf 2.6.0, sparql 3.3.2, in `gems`
  (`GEM_HOME=$PWD/gems GEM_PATH=$PWD/gems gem install --no-document --ignore-dependencies ld-patch; gem install --no-document ebnf rdf rdf-xsd sparql sxp rdf-turtle ntriples`). Runner: `ruby run_ldp.rb <data.ttl> <patch>`, `run_ldp2.rb`.
- Turtle parsers (for LD-PATCH-O10/O13): rdflib 4.2.0 (venv), n3.js 2.13.12 (`cases/n3run.cjs`, from newdefects/new-web/npm), rapper 2.0.16 (system), rdf-turtle 3.3.1 (gems).
- Conneg by profile: `venv2` (python 3.12): `pip install pyldapi flask` -> pyldapi 4.2, connegp 0.2 (+ rdflib 7.6.0).
- LDN / WebSub / LWS (npm, `npm/`, node v20.19.2): `npm i lws-server lws-test-suite lwsd ldn-inbox-server @dwk/ldn @dokieli/notifications websub-hub websub-hub-subscriber @dwk/websub @sdxc/websub @pubmahub/websub @pubmahub/feeds`
  -> lwsd 0.0.7, lws-server 0.0.4, ldn-inbox-server 1.12.0, @dwk/ldn 1.0.0-beta.2, @dokieli/notifications 1.1.0, websub-hub 0.0.9 (hyperid 1.4.1), @dwk/websub 1.0.0-beta.2, @sdxc/websub 2026.12.15, @pubmahub/feeds 0.1.1. jsonld.js 9.0.0 from newdefects/jsonld/node. curl 8.14.1.
- Looked at but not usable: PyPI `websub` 0.1.3 (pywebsub; discovery code written for an old httpx API, only reads XML bodies), PyPI `ldn` (unrelated Nintendo package), `lws-test-suite` 0.0.2 (tests servers only, no storage-description checks).

## LD Patch (all with both ldpatch-py (venv/bin/python run_ldp.py) and ld-patch ruby (ruby run_ldp.rb))
- O4: data cases/o4-*.ttl x patches cases/o4-ul-{all,0,end}.ldpatch, loop `timeout 20..30`; outputs/LD-PATCH-O4.*.txt
- O7: cases/o7-list5.ttl x cases/o7-ul-*.ldpatch; O8: cases/o8-*.ldpatch on cases/o8-data.ttl
- O10: cases/o10-example24.ttl parsed by rdflib, n3.js (`node cases/n3run.cjs`), rapper (`rapper -i turtle -o ntriples`), rdf-turtle; cases/o10-add-undeclared.ldpatch in both LD Patch tools
- O12: cases/o12-*.ldpatch; O13: cases/o13-*.ldpatch and cases/o13-{space,gt}.ttl; O14: cases/o14-*.ldpatch with run_ldp2.{py,rb}; O15: grammar label count over the spec text + cases/o15-nopath.ldpatch

## Conneg by profile
- O17: `venv2/bin/python cases/o17_conneg.py` (connegp.ProfileQsaParser and pyldapi Renderer with a stand-in request object)

## LDN / WebSub
- Servers: `node npm/node_modules/ldn-inbox-server/bin/ldn-inbox-server.js start-server --port 3821` (cwd ldnrun, env LDN_SERVER_BASEURL=http://localhost:3821 LDN_SERVER_HAS_PUBLIC_INBOX=1 LDN_SERVER_HAS_WRITABLE_INBOX=1); mock servers cases/ldn1_server.mjs 3831, cases/ldn3_mock.mjs (3841), cases/ldn11_server.mjs (3851)
- O1 `node cases/ldn1_client.mjs 3831`; O3 `node cases/ldn3.mjs` + curl POST; O4 `node cases/ldn4.mjs`; O5 curl POSTs + `node cases/ldn5.mjs`; O9 curl GETs
- O11 `node cases/ldn11.mjs` (+ curl -si); O14 `node cases/ldn14.cjs`, `node cases/ldn14b.mjs`
- O13: not tested (editorial cross-reference numbers)

## LWS
- `node npm/node_modules/lwsd/index.js --no-auth -p 3811 -r lwsdata`; `node npm/node_modules/lws-server/index.js --port 3812 --root lwsdata2`; curl GETs with several Accept values (O5), description fields (O1)
- O2: not tested (no consumer of storage descriptions exists)
