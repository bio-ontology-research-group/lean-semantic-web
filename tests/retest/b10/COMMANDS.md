# b10 commands (work dir = this directory; TMPDIR=$PWD/tmp)
Python venv `venv/` (didkit 0.3.3); other Python runs use the earlier venv in semweb-audit-scratch/newdefects/new-did/venv (multiformats 0.3.1.post4, py-multibase 2.1.0, jsonschema 4.26.0, openapi-schema-validator 0.9.0, PyYAML). `node/` reuses the earlier node_modules (multiformats 14.0.8, ajv 8.20.0, @digitalbazaar/did-method-key 5.3.0, key-did-resolver 4.0.0); `node2/` has @digitalbazaar/ezcap-express 7.3.2, @bedrock/oauth2-verifier 2.4.0, @bedrock/service-core 11.9.0, @spruceid/didkit-wasm-node (unused); `pk/` = @bedrock/vc-delivery 7.22.0 (npm pack, source read).

    PY=semweb-audit-scratch/newdefects/new-did/venv/bin/python
    $PY -I cases/O5_O8_baseconv.py            > outputs/CONTROLLED-IDS-O5_O8.python.txt
    (cd node && node O5_O8.mjs)               > outputs/CONTROLLED-IDS-O5_O8.node.txt
    (cd node && node O13_version.mjs)         > outputs/DID11-O13.node.txt
    venv/bin/python -I cases/didkit_probe.py  > outputs/DID11-O13.didkit.txt
    (cd node && node O16_derive.mjs)          > outputs/DID11-O16.node.txt
    venv/bin/python -I cases/didkit_O16.py    > outputs/DID11-O16.didkit.txt
    $PY -I cases/O11_12_13_accepted.py $PWD/cases > outputs/VCALM-O11_12_13.python.txt
    (cd node && node O11_12_13_ajv.mjs 2>/dev/null) > outputs/VCALM-O11_12_13.ajv.txt
    (cd node && node O19_index.mjs)           > outputs/VCALM-O19.ajv.txt
    $PY -I cases/O19_index.py                 > outputs/VCALM-O19.python.txt
    (cd node2 && node O5_delete.mjs)          > outputs/VCALM-O5.ezcap-express.txt
