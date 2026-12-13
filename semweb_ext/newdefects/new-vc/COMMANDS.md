# new-vc: commands

All installs are under `$DATA/newdefects/new-vc/` (`$DATA` = the audit scratch directory). Node v20.19.2, npm 9.2.0, Python 3.12.12.

## Set-up

    cd $DATA/newdefects/new-vc/node
    export npm_config_cache=$DATA/newdefects/new-vc/npmcache TMPDIR=$DATA/newdefects/new-vc/tmp
    npm install @digitalbazaar/data-integrity @digitalbazaar/ecdsa-sd-2023-cryptosuite @digitalbazaar/ecdsa-rdfc-2019-cryptosuite \
      @digitalbazaar/ecdsa-xi-2023-cryptosuite @digitalbazaar/vc-bitstring-status-list @digitalbazaar/bls12-381-multikey \
      @digitalbazaar/ecdsa-multikey base45 @sd-jwt/core @sd-jwt/sd-jwt-vc @sd-jwt/hash multiformats did-resolver jsonld \
      @digitalbazaar/data-integrity-context @digitalbazaar/multikey-context @digitalbazaar/vc varint \
      @4sure-tech/vc-bitstring-status-lists @interop/vc-bitstring-status-list
    ln -s <repo>/semweb_ext/newdefects/new-vc/cases cases      # so that bare imports find node_modules
    python3 -m venv ../venv && ../venv/bin/pip install base45 cbor2
    git clone --depth 1 https://github.com/GoPlausible/did-url-dereferencer.git ../dl/dud   # commit 64bae9c
    (cd ../dl/dud && npm install && npx tsc -p tsconfig.build.json)
    ln -s ../dl/dud dud

## Runs (from `$DATA/newdefects/new-vc/node`; `R` = `node --preserve-symlinks --preserve-symlinks-main`)

    R cases/nvcx1_proofset.mjs        > outputs/NVCX-1.jsigs-data-integrity.txt      # also NVCX-2 (copy)
    R cases/nvcx5_8_sd.mjs            > outputs/NVCX-8.ecdsa-sd-2023-digitalbazaar.txt  # also NVCX-5 (copy)
    ../venv/bin/python -I cases/nvcx5_example90.py cases/ecdsa_example90_proofvalue.txt > outputs/NVCX-5.spec-example90.txt
    R cases/nvcx6_base64url.mjs       > outputs/NVCX-6.node-multiformats.txt
    R cases/nvcx7_bls_prefix.mjs      > outputs/NVCX-7.bls12-381-multikey.txt
    R cases/nvcx_bsl_size.mjs         > outputs/NVCX-9.4sure-bsl.txt                  # also NVCX-10 (copy)
    R cases/nvcx_didurl_pathext.mjs literal; R cases/nvcx_didurl_pathext.mjs strict   > outputs/NVCX-12.did-url-dereferencer.txt
    R cases/nvcx_sdjwt_disclosure.mjs > outputs/NVCX-13.sd-jwt-core.txt
    R cases/nvcx16_base45.mjs         > outputs/NVCX-16.node-base45.txt
    ../venv/bin/python -I cases/nvcx16_base45.py cases/vcb_example20.txt > outputs/NVCX-16.python-base45.txt
    R cases/nvcx_xi.mjs               > outputs/NVCX-17.ecdsa-xi-2023-digitalbazaar.txt   # also NVCX-18 (copy)

The multicodec table line (outputs/NVCX-7.multicodec-table.txt) is `grep bls12_381` of `https://raw.githubusercontent.com/multiformats/multicodec/master/table.csv`.
`outputs/NVCX-3.*` and `outputs/NVCX-4.*` are source excerpts (data-integrity 2.5.0, `lib/DataIntegrityProof.js`), not run output.
`cases/cid_base.cjs` is Examples 18 and 19 of Controlled Identifiers 1.0 copied verbatim from the saved document (with `var` added before `baseMap`).
`cases/vcb_example20.txt` and `cases/ecdsa_example90_proofvalue.txt` are extracted from the saved HTML of the specifications.

## Read-only searches (GitHub, through `gh`)

Issue and pull request searches in w3c/vc-data-integrity, vc-di-ecdsa, cid, vc-bitstring-status-list, did-resolution, vc-jose-cose, vc-barcodes, vc-forgery-defense; editor's drafts fetched with curl from `raw.githubusercontent.com/<repo>/main/index.html`. Nothing was posted.
