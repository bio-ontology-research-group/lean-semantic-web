# Batch c20 commands
Work dir: . ; HOME=$W/home TMPDIR=$W/tmp. Python venv `venv/` (pydid 0.5.3, PyLD 3.3.0, jwcrypto 1.6.4, base58 2.2.0, py-multibase 2.1.0, multiformats 0.3.1.post4, requests), npm project `node/` (did-resolver 6.0.0, web-did-resolver 3.2.0, @digitalbazaar/did-io 2.2.0, @digitalbazaar/ed25519-multikey, jsonld 9.0.0, jose 6.3.1, multiformats, base58-universal). Node 20.19.2, Java 21.0.11, Go 1.24.4, Ruby 3.3.8, jq.
Spec examples extracted from the saved spec HTML with `venv/python cases/extract.py <html> cases/<x>_examples.json` (printed comments removed).
NDID-5: python3 -I cases/NDID-5.py; node cases/NDID-5.mjs; java -Xmx512m cases/java/F5.java; go run cases/NDID-5.go; ruby cases/NDID-5.rb
NDID-10: venv/bin/python -I cases/NDID-10.py ; (cd node; node NDID-10.mjs)
O7/O9: (cd node; node b58.mjs; node b58spec.mjs); venv/bin/python -I cases/b58.py
O11: venv/bin/python -I cases/CIDO11.py ; (cd node; node cido11.mjs)
O12: local http+https server (cases/srv/server.mjs, random ports, stopped afterwards); (cd node; NODE_EXTRA_CA_CERTS=../cases/srv/cert.pem node o12.mjs PA PB PC); venv/bin/python -I cases/o12.py PA PB PC
O13: (cd node; node o13.mjs); venv/bin/python -I cases/o13.py
O14/O21: (cd node; node o14.mjs); venv/bin/python -I cases/o14.py
O20: bash cases/o20.sh ; (cd node; node o20.mjs)
O24: (cd node; node o24.mjs); venv/bin/python -I cases/o24.py
O26: (cd node; node o26.mjs); venv/bin/python -I cases/o26.py
DID-CORE-O1: (cd node; node c1.mjs); venv/bin/python -I cases/c1.py
DID-CORE-O2: bash cases/o2.sh
NDID-17/18/19: not run (no VCALM holder/status service installable; no MongoDB for the Bedrock modules).
