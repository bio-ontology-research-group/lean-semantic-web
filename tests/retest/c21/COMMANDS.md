# c21: commands (work dir = .; HOME=$W/home, TMPDIR=$W/tmp, npm cache in $W/tmp)
Python 3.12.12 venv `venv/`: pydid 0.5.3, PyLD 3.3.0, multiformats 0.3.1, rdflib 7.6.0 (pip).
Node v20.19.2 `node/` (npm): jsonld 9.0.0, did-resolver 6.0.0, key-did-resolver 4.0.0, web-did-resolver 3.2.0, @web5/dids 1.2.0,
  @digitalbazaar/did-method-key 5.3.0, @digitalbazaar/ed25519-multikey 1.3.1, @digitalbazaar/did-method-web 1.0.1, multiformats 14.0.8.
Others: go1.24.4, jq-1.7, ruby 3.3.8 (json 2.7.2). No network used except package download; did:web resolvers get their
document from an in-process fake fetch (no sockets). The node scripts live in node/ (copies in cases/).
    venv/bin/python -I cases/extract_ex.py                      # Examples 31, 32 of DID Core from the saved text
    venv/bin/python -I cases/pydid_docs.py                      > outputs/DID-CORE-O5.pydid.txt   (copied to DID11-O5)
    (cd node; node expand.mjs ../cases/ex17.json)               > outputs/DID-CORE-O7.jsonldjs.txt ; cases/expand_py.py ex17.json > ...O7.pyld.txt
    (cd node; node expand.mjs ../cases/ex32.json ; fig4_ld.json) > outputs/DID-CORE-O4.jsonldjs.txt ; same with expand_py.py > O4.pyld.txt
    venv/bin/python -I cases/fig3_id.py ; (cd node; node fig3_id.mjs)       # DID11-O3
    venv/bin/python -I cases/o9.py ; (cd node; node o9.mjs)                  # DID-CORE-O9
    cases/dup.py, node dup.mjs, jq, go run (dup_go.go), ruby JSON.parse      # DID-CORE-O11
    cases/nums_py.py, node nums.mjs, go run nums_go.go                       # DID-CORE-O10
    cases/o7_types.py, expand of o7_types.json                               # DID11-O7
    (cd node; node o8.mjs) ; pydid DID/DIDUrl                                # DID11-O8
    (cd node; node key1.mjs; node key2.mjs)                                  # DID11-O15
    (cd node; node key3.mjs)                                                 # DID11-O17, O18
    (cd node; node web1.mjs; node web2.mjs; node web3.mjs)                   # DID11-O19..O21
