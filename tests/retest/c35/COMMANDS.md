# c35 (VC-EXTRAS-O13..O26, VC-SCHEMA-BARCODES-O1..O7): commands

Work directory: `.` (`W`). All runs with
`HOME=$W/home TMPDIR=$W/tmp npm_config_cache=$W/npmcache`; no tool wrote to /tmp or contacted a service (the only
network use was package downloads; the one server used is a local test server on a random port 20000-40000 that exits
with its script). Python 3.12.12, Node v20.19.2, jq 1.7, Ruby 3.3.8.

## Installs
    python3 -m venv venv && venv/bin/pip install jsonschema referencing rfc3339-validator email-validator jsonschema-rs pyld cbor2 pycose
    venv/bin/pip install "cbor2<6"          # pycose 1.1.0 cannot decode with cbor2 6.3, so cbor2 5.9.0 is used
    cd node && npm init -y && npm install ajv ajv-formats @hyperjump/json-schema jsonld did-resolver did-jwt jose \
       @sphereon/did-uni-client @digitalbazaar/vc-bitstring-status-list @4sure-tech/vc-bitstring-status-lists \
       @transmute/verifiable-credentials did-jwt-vc @interop/vc-bitstring-status-list @auth0/cose
    ln -s ../cases node/cases
Versions: jsonschema 4.26.0, jsonschema_rs 0.66.1, PyLD 3.3.0, pycose 1.1.0, cbor2 5.9.0, ajv 8.20.0, ajv-formats 3.0.1,
@hyperjump/json-schema 1.18.1, jsonld 9.0.0, did-resolver 6.0.0, did-jwt 9.0.3, did-jwt-vc 5.0.2, jose 6.3.1,
@sphereon/did-uni-client 0.6.4, @digitalbazaar/vc-bitstring-status-list 2.0.1, @4sure-tech/vc-bitstring-status-lists 0.1.0,
@transmute/verifiable-credentials 0.3.4, @auth0/cose 1.0.2.
did-url-dereferencer 0.1.0 (GoPlausible, commit 64bae9c) is the earlier install, used read-only from
`<work>/newdefects/new-vc/dl/dud/lib` (no network fetching: `fetch: {enabled: false}`).

## Runs (from $W; node scripts from $W/node)
    # VC-SCHEMA-BARCODES-O3..O7 (cases/*.json; O7b = Example 16 with a top-level $schema added)
    for c in O3 O4 O5 O6 O7 O7b; do
      venv/bin/python -I cases/js_run.py $c > outputs/VC-SCHEMA-BARCODES-$c.py.txt
      (cd node; node js_run.mjs $c) > outputs/VC-SCHEMA-BARCODES-$c.node.txt
    done
    # VC-SCHEMA-BARCODES-O1 (cases/ex5_literal.txt, ex6_literal.txt, ex5_trailing_comma_fixed.txt)
    venv/bin/python -I cases/parse_py.py cases/ex5_literal.txt cases/ex6_literal.txt
    node -e "JSON.parse(require('fs').readFileSync(f,'utf8'))"; jq . FILE; ruby cases/parse_rb.rb FILE   > outputs/VC-SCHEMA-BARCODES-O1.parsers.txt
    # VC-EXTRAS-O13
    (cd node; node o13_didjwt.mjs)       > outputs/VC-EXTRAS-O13.did-jwt.txt
    # JSON readers on cases/jose_ex11.txt (python, node, jq, ruby) and node/o13_jose_hdr.mjs > outputs/VC-EXTRAS-O13.json-parsers.txt
    # VC-EXTRAS-O14/O16/O18
    (cd node; node o14_16_18_dud.mjs)    > outputs/VC-EXTRAS-O14.did-url-dereferencer.txt (copies for O16, O18)
    (cd node; node o14_didresolver.mjs)  > outputs/VC-EXTRAS-O14.did-resolver.txt
    grep -rn -i "INVALID_DID_DOCUMENT\|REPRESENTATION_NOT_SUPPORTED" <dud>/src node/node_modules/did-resolver/lib/index.mjs   > outputs/VC-EXTRAS-O14.source-search.txt
    # VC-EXTRAS-O19, O21 (local http server on a random port, killed with the script)
    (cd node; node o19_http.mjs)         > outputs/VC-EXTRAS-O19.http-binding.txt (copy for O21)
    # VC-EXTRAS-O22
    (cd node; node o22_vcclaim.mjs)      > outputs/VC-EXTRAS-O22.vc-jose-libs.txt
    # VC-EXTRAS-O24
    (cd node; node o24_bsl.mjs)          > outputs/VC-EXTRAS-O24.bsl-libs.txt
    # VC-EXTRAS-O26
    (cd node; node o26_jsonld.mjs)       > outputs/VC-EXTRAS-O26.jsonld-js.txt
    venv/bin/python -I cases/o26_pyld.py > outputs/VC-EXTRAS-O26.pyld.txt
    venv/bin/python -I cases/o26_cose.py > outputs/VC-EXTRAS-O26.cose.txt
    (cd node; node o26_cose.mjs)         > outputs/VC-EXTRAS-O26.auth0-cose.txt
    python3 gen_json.py                  # builds the out JSON from the saved outputs (output lines are copied verbatim)

Notes: the "examples" JSON-LD context (credentials/examples/v2) is not available offline, so Example 4/6 cases use the
VC v2 context from @digitalbazaar/credentials-context plus an inline `@vocab` for the examples namespace; the schema
cases without network use local copies of the example schemas (Example 16's remote $ref to the Data Model schema is left out).
