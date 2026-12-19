# c36: commands

Work directory: `.` (`W`). Node v20.19.2, npm 9.2.0, Python 3.12.
Every run used `HOME=$W/home TMPDIR=$W/tmp npm_config_cache=$W/npmcache`; no network was used except to download packages. No server was started.

## Set-up

    cd $W/node2 && npm init -y
    npm install @digitalbazaar/pdf417-dl-canonicalizer aamva-parser aamvajs ajv ajv-formats @cfworker/json-schema multiformats base64url \
        @digitalbazaar/vc @digitalcredentials/vc @digitalbazaar/credentials-context jsonld
    python3 -m venv $W/venv && $W/venv/bin/pip install pyld rdflib jsonschema referencing
    ln -s ../node2/node_modules $W/cases/node_modules                      # bare imports find the packages
    mkdir $W/cases/vcx && ln -s <work>/newdefects/new-vc/node/node_modules $W/cases/vcx/node_modules   # earlier install, read-only (4sure BSL library)

Versions: jsonld (jsonld.js) 9.0.0, PyLD 3.3.0, rdflib 7.6.0, ajv 8.20.0, @cfworker/json-schema 4.1.9, jsonschema 4.26.0, referencing 0.37.0,
@digitalbazaar/vc 7.3.0, @digitalcredentials/vc 10.0.2, @digitalbazaar/pdf417-dl-canonicalizer 1.2.1, aamvajs 0.1.1, aamva-parser 1.7.0 (installed, not usable: parses only the DL subfile),
multiformats 14.0.8, base64url 3.0.1, Node Buffer (v20.19.2), Python base64 (3.12), @4sure-tech/vc-bitstring-status-lists 0.1.0.

## Inputs extracted from the saved specification HTML (`cases/`)

    python3 cases/mkbytes.py                 # needs cases/example13_bytes.txt and example21_bytes.txt (text of Barcodes Examples 13 and 21, copied from the saved HTML);
                                             # writes cases/example13.bin and example21.bin (the escapes \n \r \x1e turned into bytes)
    cases/vcjs_example{3,4,17,18,19}.json    # JSON of VC JSON Schema Examples 3, 4, 17, 18, 19, copied from the saved HTML
    cases/credentials_v2_context.json        # the credentials v2 context, from @digitalbazaar/credentials-context 3.2.0

## Runs (from `$W`)

    # VC-SCHEMA-BARCODES-O8
    node cases/o8_jsonld.mjs vcjs_example17.json                         > outputs/VC-SCHEMA-BARCODES-O8.jsonld.js.txt
    venv/bin/python -I cases/o8_pyld.py cases/vcjs_example17.json        > outputs/VC-SCHEMA-BARCODES-O8.pyld.txt
    venv/bin/python -I cases/o8_rdflib.py cases/vcjs_example17.json      > outputs/VC-SCHEMA-BARCODES-O8.rdflib.txt
    # VC-SCHEMA-BARCODES-O9
    node cases/o9_lookup.mjs                                             > outputs/VC-SCHEMA-BARCODES-O9.js.txt
    venv/bin/python -I cases/o9_lookup.py | tail -8                      > outputs/VC-SCHEMA-BARCODES-O9.python.txt
    # VC-SCHEMA-BARCODES-O10
    node cases/o10_type.mjs                                              > outputs/VC-SCHEMA-BARCODES-O10.vc-libraries.txt
    # VC-SCHEMA-BARCODES-O17
    node cases/o17_canon.mjs                                             > outputs/VC-SCHEMA-BARCODES-O17.pdf417-dl-canonicalizer.txt
    # VC-SCHEMA-BARCODES-O18
    node cases/o18_b64.mjs                                               > outputs/VC-SCHEMA-BARCODES-O18.node.txt
    venv/bin/python -I cases/o18_b64.py                                  > outputs/VC-SCHEMA-BARCODES-O18.python.txt
    # VC-SCHEMA-BARCODES-O19
    node cases/o19_zz_length.cjs aamvajs                                 > outputs/VC-SCHEMA-BARCODES-O19.aamvajs.txt
    node cases/o19_zz_length.cjs dbcanon                                 > outputs/VC-SCHEMA-BARCODES-O19.pdf417-dl-canonicalizer.txt
    # VC-EXTRAS-X1
    (cd cases/vcx && node vc_extras_x1_size.mjs)                         > outputs/VC-EXTRAS-X1.4sure-bsl.txt
    grep -c statusSize in the other two status-list libraries            > outputs/VC-EXTRAS-X1.other-libraries.txt

The `python strict base64url alphabet check` lines in the O18 Python output come from a regular expression in the test script, not from a library; they are not used as a tool result.
In `cases/o9_lookup.mjs`, ajv prints "unknown format email ignored" warnings because ajv-formats was not loaded; they do not affect the result.

## Searched, nothing usable found (VC-SCHEMA-BARCODES-O11, -O12, -O23, -O25, -O29, -O30, -X1)

    npm search (queries: vc forgery defense witness, forgery-defense, WitnessListCredential, witness list credential, vc json schema credential, vc-json-schema, JsonSchemaCredential,
                digestSRI credential schema, verifiable credential barcodes, vc-barcodes, aamva pdf417 credential)
    npm view @digitalbazaar/vc-barcodes, @digitalbazaar/vc-json-schema, @digitalbazaar/vc-schema, vc-json-schema-validator, vc-forgery-defense, @digitalbazaar/vc-forgery-defense   -> 404
    PyPI JSON lookups vc-barcodes, vc-forgery-defense, vcforgerydefense, vc-json-schema, vc-witness-list                                                              -> 404
    npm pack @dsnp/verifiable-credentials 0.0.3 and read its index.js (source reading only, not run)

Results: only the JSON-LD context packages exist for Barcodes; no Forgery Defense implementation exists; the only JsonSchemaCredential processor (@dsnp/verifiable-credentials 0.0.3) validates with ajv,
does not look at digestSRI and has no Success/Failure/Indeterminate result.
