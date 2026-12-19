# c13 commands (all run with HOME=$W/home, TMPDIR=$W/tmp; W = this directory)

Tools (all local): roc-validator 0.14.0 and rocrate (ro-crate-py) 0.17.0 in the earlier venv
(<work>/newdefects/new-data/venv-rc), run offline with the w3id RO-Crate 1.2 context
seeded into its HTTP cache from the saved spec copy (seed.py); rdflib 7.6.0, PyLD 3.3.0, json5 0.17.3, rfc3987 in tools/venv;
jsonld.js 9.0.0, json5 2.2.3, url-relative 1.0.0 in tools/js (npm); node v20.19.2, jq 1.7, Python 3.12.12;
shapetrees-java 0.9.11 (GitHub source zip of the tag, built with Maven 3.9.9; only change: lombok bumped to 1.18.34 via
-Dlombok.version so it compiles on JDK 21) in tools/st.

Example blocks: extracted from the saved spec pages (full/ro-crate/blocks.json) into cases/o10/<page>.<n>.json.
Crate inputs are built by `python3 cases/mk.py` (cases/o11-... o22-...), cases/o17, cases/o24-*.

- O10:  tools/venv/bin/python cases/o10-parse.py cases/o10 ; node cases/o10-node.cjs cases/o10 ; jq . <each file>
- O11-O14, O18, O19, O21, O22, O24, O15 (validator part):  ./val.sh cases/<dir>      (rocrate-validator validate --offline --skip-availability-check -l recommended)
- O12:  tools/venv/bin/python cases/o12-date.py ; node -e 'Date.parse(...)'
- O13:  tools/../venv-rc/bin/python cases/rocratepy.py cases/o13-spec cases/o13-fixed
- O14, O24:  tools/venv/bin/python cases/o14-rdflib.py cases/o14-spec cases/o14-fixed   (O24 uses cases/o15-rdflib.py)
- O15:  tools/venv/bin/python cases/o15-pyld.py cases/o15-tests ; node cases/o15-jsonldjs.cjs cases/o15-tests ; tools/venv/bin/python cases/o15-rdflib.py cases/o15-tests
- O17:  bash cases/o17-run.sh
- O20:  node cases/o20.cjs ; tools/venv/bin/python cases/o20.py
- O25:  local http.server on a random port serving one file; venv-rc/bin/python cases/o25.py <port>  (server stopped afterwards)
- Shape Trees (O9, O13, O15): python3 cases/st/mock_server.py <port>  (local mock server, stopped afterwards);
    java -Xmx2g -cp "$(cat tools/st/fullcp.txt):cases/st/classes" Probe http://127.0.0.1:<port> discover|plant /A/res1 ...
