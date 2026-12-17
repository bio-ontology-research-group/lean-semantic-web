# Group new-did: commands

Scratch and installs: `$DATA/semweb-audit-scratch/newdefects/new-did/` with `$DATA=<data>`
(Python venv `venv/`, npm project `node/`, npm tarballs `pk/`). Python 3.12.12, Node 20.19.2, OpenJDK 21.0.11.

Installs:

    python3 -m venv venv
    venv/bin/pip install py-multibase multiformats rdflib pyld isodate python-dateutil jsonschema pyyaml openapi-schema-validator
    cd node && npm init -y && npm i multiformats jsonld did-resolver key-did-resolver uint8arrays ajv \
        @digitalbazaar/did-method-key @digitalbazaar/ed25519-multikey @digitalbazaar/bls12-381-multikey
    cd pk && npm pack @bedrock/vc-delivery   # source read only (version 7.22.0)

Runs (inputs in `cases/`, outputs in `outputs/`; `H` is this directory, node scripts were copied into `node/` to resolve imports):

    # NDID-9, NDID-15 (relative DID URLs)
    venv/bin/python -I $H/cases/relurl.py                      > outputs/NDID-9.python.txt
    (cd node && node relurl.mjs)                               > outputs/NDID-9.node.txt
    venv/bin/python -I $H/cases/relurl_pyld.py                 > outputs/NDID-9.pyld.txt
    venv/bin/python -I $H/cases/relurl_authority.py            > outputs/NDID-9.pyld_authority.txt
    java -Xmx512m $H/cases/Rel.java                            > outputs/NDID-9.java.txt
    # NDID-12, 13, 14 (did:key)
    (cd node && node didkey.mjs)                               > outputs/NDID-12.node.txt (copied to NDID-13, NDID-14)
    # NDID-2 (BLS prefix)
    (cd node && node bls_prefix.mjs)                           > outputs/NDID-2.node-varint.txt
    (cd node && node bls_export.mjs)                           > outputs/NDID-2.bls12-381-multikey.txt
    # NDID-3, NDID-4 (base encoding)
    (cd node && node baseenc.mjs)                              > outputs/NDID-3.node.txt (copied to NDID-4)
    venv/bin/python -I $H/cases/multibase_value.py             > outputs/NDID-3.python.txt (copied to NDID-7)
    # NDID-5 (fragment)
    (cd node && node ex20_fragment.mjs)                        > outputs/NDID-5.node.txt
    # NDID-6 (vocabulary form)
    venv/bin/python -I $H/cases/vocab_form.py $H/cases $DATA/semweb-audit-scratch/full/controlled-ids/src/security-vocab.ttl > outputs/NDID-6.python.txt
    (cd node && node expand_cid.mjs $H/cases)                  > outputs/NDID-6.jsonldjs.txt
    venv/bin/python -I $H/cases/expand_cid_pyld.py $H/cases    > outputs/NDID-6.pyld.txt
    # NDID-20 (VPR type)
    venv/bin/python -I $H/cases/vpr_schema.py $H/cases         > outputs/NDID-20.openapi-schema-validator.txt
    (cd node && node vpr_ajv.mjs)                              > outputs/NDID-20.ajv.txt

Field evidence was read with `gh issue view` / `gh issue list` / `gh search issues` (read only) on w3c/cid, w3c/did,
w3c/vcalm and w3c-ccg/did-key-spec; editor's drafts were fetched from raw.githubusercontent.com (main branch, 12 Dec 2026).
`cases/multicodec_rows.csv` is an excerpt of https://raw.githubusercontent.com/multiformats/multicodec/master/table.csv.

Outputs for NDID-9 are copied to NDID-15 (same passage in DID Core 1.0).
