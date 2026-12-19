# c22 commands (work dir = this directory; HOME=$W/home, TMPDIR=$W/tmp, GOPATH/GOCACHE under $W)
Tools: js `multiformats` 14.0.8 (node 20.19.2, reused node_modules of newdefects/new-did), python `py-multibase` 2.1.0 (venv of newdefects/new-did, Python 3.12.12),
go `github.com/multiformats/go-multibase` v0.3.0 (Go 1.24.4, built in gomb/), LinkChecker 10.6.0 + html2text 2025.4.15 + openapi-schema-validator 0.9.0 in venv/,
ajv 8.20.0, @digitalbazaar/zcap 9.0.3 (npm i in zc/), lynx 2.9.2, jq 1.7, ruby 3.3.8.
Multibase (T in O1 O2 O5 O6 O7 O8 O9 O10), output outputs/MULTIBASE-$T.<tool>.txt:
    (cd node && node mbtests.mjs $T)
    $NDID/venv/bin/python -I cases/mbtests.py $T
    ./gomb.bin $T            # built: (cd gomb && go build -o ../gomb.bin .)
DID11-O22: example 1 of the did:web page extracted to cases/DID11-O22.did-web-example1.json; parsed with python json, node JSON.parse, jq, ruby JSON, go encoding/json (cases/jsonchk.go).
VCALM-O14: lynx -dump -nolist -width=200 vcalm-1.0.html ; venv/bin/python -I html2text (see outputs/VCALM-O14.*).
VCALM-O10: venv/bin/python -I cases/vcalm_o10.py $W ; (cd node && node o10_ajv.mjs $W)
VCALM-O4: (cd zc && node o4.mjs)
Not run (no runnable implementation): MULTIBASE-O3, O4, O13, VCALM-O6, O7.
