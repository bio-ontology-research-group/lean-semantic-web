# Commands for group new-data (ids NDX-1 ... NDX-23)

`$DATA` = `<scratch>/newdefects/new-data` (installs, fetched documents under `$DATA/cur`, issue lists under `$DATA/issues`).
`$CASES` = `semweb_ext/newdefects/new-data/cases`. Outputs: `outputs/<id>.<tool>.txt`.

## Installs (all local, caches deleted afterwards)

    cd $DATA/cborld && npm init -y && npm install @digitalbazaar/cborld          # 8.1.0
    cd $DATA/ajv    && npm init -y && npm install ajv@8 ajv-formats                # ajv 8.20.0
    cd $DATA/wot    && npm init -y && npm install @node-wot/td-tools @node-wot/core # 0.9.0 / 0.9.2
    python3 -m venv $DATA/venv    && $DATA/venv/bin/pip install jsonschema rdflib pyshacl pyyaml rfc3987
    python3 -m venv $DATA/venv-np && $DATA/venv-np/bin/pip install nanopub          # 2.3.0
    python3 -m venv $DATA/venv-rc && $DATA/venv-rc/bin/pip install roc-validator rocrate
    # ShEx.js, PyShEx and rudof reused from <scratch>/newdefects/shex/

## CBOR-LD (NDX-2, 3, 4, 5, 6)

    cp $CASES/cborld-test.mjs $DATA/cborld/t.mjs; cd $DATA/cborld
    node t.mjs 10   # NDX-2  -> outputs/NDX-2.cborld.txt
    node t.mjs 11   # NDX-3
    node t.mjs 13   # NDX-4 (plus an instrumented private copy of lib/ActiveContext.js with a console.log in _revertTermMap)
    node t.mjs 14   # NDX-5
    node t.mjs 15   # NDX-6

## WoT TD (NDX-8, 9, 10, 11)

    cd $DATA/ajv && TD_SCHEMA=<saved>/full/wot-td/src/td-schema-v1.1.json node ajv-validate.mjs $CASES/ndx8-*.json
    DATA=$DATA $DATA/venv/bin/python -W ignore $CASES/wot-validate.py $CASES/ndx8-*.json     # python-jsonschema + pyshacl
        # shapes: https://raw.githubusercontent.com/w3c/wot-thing-description/{REC1.1,main}/validation/td-validation.ttl
        # context: https://www.w3.org/2022/wot/td/v1.1 (inlined in place of the URL)
    cd $DATA/wot && NODE_PATH=$DATA/wot/node_modules node $CASES/nodewot-test.cjs $CASES/ndx9-both-readonly-writeonly.td.json
    cd $DATA/wot && NODE_PATH=$DATA/wot/node_modules node $CASES/nodewot-test.cjs $CASES/ndx10-event-data-readonly.td.json
    curl https://www.iana.org/assignments/core-parameters/core-parameters.xml | grep -B2 -A6 "td+json\|tm+json"   # NDX-11

## FHIR RDF (NDX-12, 13, 14)

    # ShEx.js:
    shex-validate -x $CASES/ndx12-mini.shex -s IntHolder -d $CASES/ndx12-int-xsdint.ttl -n http://example.org/x/1 -Q   # etc., see outputs
    # PyShEx (flattened schema):
    python $CASES/pyshex-run.py $CASES/ndx12-flat.shex $CASES/ndx12-int-xsdint.ttl IntHolder
    $DATA/venv/bin/python $CASES/ndx14-stems.py

## Nanopublications (NDX-15)

    $DATA/venv-np/bin/python $CASES/ndx15-check.py $CASES/ndx15-*.trig
    $DATA/venv-np/bin/python $CASES/ndx15-sign.py        # random throw-away RSA key, nothing is published

## RO-Crate (NDX-16, 17, 18)

    $DATA/venv-rc/bin/rocrate-validator validate --skip-availability-check --no-paging --output-format json --output-file X.json $CASES/ndx16-val
    $DATA/venv-rc/bin/rocrate-validator validate --packaging-mode detached --skip-availability-check --no-paging --output-format json --output-file X.json $CASES/ndx17-detached-root-dot/ro-crate-metadata.json
    $DATA/venv-rc/bin/python $CASES/ndx16-rocratepy.py $CASES/ndx16-ref $CASES/ndx16-val

## Not run

NDX-1, NDX-7, NDX-14 (no behaviour), NDX-19 to NDX-23 (no implementation of the current Shape Trees algorithms).
Fetched documents and issue lists used for "prior knowledge" are in `$DATA/cur` and `$DATA/issues` (not copied into the repository).
