# c34: commands (batch c34: new-vc, 15 entries)

All paths are under the work directory `$W` = `.`. Node v20.19.2, npm 9.2.0, Python 3.12, Rust/cargo 1.95.0.
Nothing was written to /tmp or the real home: every command was run with
`HOME=$W/home TMPDIR=$W/tmp` (plus `npm_config_cache=$W/npmcache`, `PIP_CACHE_DIR=$W/tmp/pipcache`, `RUSTUP_HOME=~/.rustup` read-only, `CARGO_HOME=$W/cargohome`, `CARGO_TARGET_DIR=$W/cargotarget`). No network use except package downloads (npm, PyPI, crates.io) and read-only searches of package indexes and the public GitHub repository search API.

## Installed tools and versions

JavaScript, `$W/npm` (`cases/node_modules` is a symlink to it):
`@transmute/verifiable-credentials` 0.3.4 (with `@transmute/vc-jwt-sd` 0.1.4, `@transmute/cose` 0.2.12, `jose` 5.10.0), `@digitalbazaar/data-integrity` 2.5.0, `jsonld-signatures` 11.6.0,
`@digitalbazaar/ecdsa-rdfc-2019-cryptosuite` 1.3.0, `@digitalbazaar/ecdsa-sd-2023-cryptosuite` 3.4.1, `@digitalbazaar/di-sd-primitives` 3.3.0, `@digitalbazaar/ecdsa-multikey` 1.8.0,
`@4sure-tech/vc-bitstring-status-lists` 0.1.0, `did-resolver` 6.0.0, `multiformats` 14.0.8, `base58-universal` 2.0.0.
Also used read-only from an earlier round: did-url-dereferencer (GoPlausible, commit 64bae9c) in `<work>/newdefects/new-vc/dl/dud`.
Python venv `$W/venv`: `base58` 2.2.0, `py-multibase` 2.1.0.
Rust, `$W/rs` (crate `ssitest`, `ssi` =0.16.0 with features w3c, ed25519, secp256r1; ssi-vc-jose-cose 0.7.0, ssi-data-integrity 0.4.0, ssi-data-integrity-suites 0.4.0, ssi-di-sd-primitives 0.3.0, ssi-status 0.8.1, ssi-dids 0.5.0).

## Set-up

    export HOME=$W/home TMPDIR=$W/tmp npm_config_cache=$W/npmcache
    cd $W/npm && cp <work>/newdefects/new-vc/node/package.json .
    npm install --no-audit --no-fund @transmute/verifiable-credentials base58-universal @digitalbazaar/eddsa-rdfc-2022-cryptosuite \
      @digitalbazaar/ed25519-multikey @digitalbazaar/di-sd-primitives did-resolver key-did-resolver web-did-resolver multiformats
    npm install --no-audit --no-fund jsonld-signatures @digitalbazaar/credentials-context
    ln -s ../npm/node_modules $W/cases/node_modules
    python3 -m venv $W/venv && PIP_CACHE_DIR=$W/tmp/pipcache $W/venv/bin/python -m pip install base58 py-multibase
    export RUSTUP_HOME=~/.rustup CARGO_HOME=$W/cargohome CARGO_TARGET_DIR=$W/cargotarget
    cd $W/rs && cargo build --release --bin nvcx14 --bin o27 --bin dis --bin didr --bin bsl
    cp .../ssi-data-integrity-0.4.0/tests/{ecdsa_sd_2023/signature.json,ecdsa_rdfc_2019/p256_signature.json,ecdsa_rdfc_2019/p256_verification.json} -> cases/ssi_*.json  (test vectors shipped with the crate: the W3C specification examples)

## Runs (JavaScript runs from `$W/cases`; `R` = `node --preserve-symlinks --preserve-symlinks-main`)

    R nvcx14_sdjwt.mjs                                   > outputs/NVCX-14.transmute.txt
    $W/cargotarget/release/nvcx14                        > outputs/NVCX-14.ssi-vc-jose-cose.txt
    # NVCX-20: no implementation found (npm / PyPI / crates.io name and keyword searches, GitHub repository search): untestable
    R di_o5_o6_o15_o18.mjs                               > (split into) outputs/VC-DATA-INTEGRITY-O{5,6,15,18}.digitalbazaar.txt
    dis sign cases/ssi_ecdsa_rdfc_2019_p256_signature.json   > outputs/VC-DATA-INTEGRITY-O5.ssi.txt
    dis verify cases/ssi_o6_{ok,type_wrong,suite_wrong,both_wrong}.json  > outputs/VC-DATA-INTEGRITY-O6.ssi.txt   # copies of the p256 verification vector with proof.type / proof.cryptosuite changed
    R cid_vectors.mjs                                    > outputs/VC-DATA-INTEGRITY-O9.js-libs.txt (same file as ...O10.js-libs.txt; one run covers both)
    $W/venv/bin/python -I cid_py.py                      > outputs/VC-DATA-INTEGRITY-O10.python-base58.txt
    dis verify cases/ssi_o15_{noproof,stringproof,undefined_verify}.json ; dis sign cases/ssi_o15_undefined_sign.json  > outputs/VC-DATA-INTEGRITY-O15.ssi.txt
    R di_o26_o27.mjs                                     > (split into) outputs/VC-DATA-INTEGRITY-O26.digitalbazaar.txt, ...O27.digitalbazaar.txt
    dis sign cases/ssi_ecdsa_sd_2023_signature.json ; dis sign cases/ssi_ecdsa_rdfc_2019_p256_signature.json  > outputs/VC-DATA-INTEGRITY-O26.ssi.txt
    $W/cargotarget/release/o27                           > outputs/VC-DATA-INTEGRITY-O27.ssi-di-sd-primitives.txt
    R did_nomethod.mjs                                   > outputs/VC-EXTRAS-O5.did-resolver-and-dereferencer.txt
    $W/cargotarget/release/didr                          > outputs/VC-EXTRAS-O5.ssi-dids.txt
    R bsl_o11_4sure.mjs                                  > outputs/VC-EXTRAS-O11.4sure-bsl.txt
    $W/cargotarget/release/bsl                           > outputs/VC-EXTRAS-O11.ssi-status.txt
    # O19: saved specification text excerpt: outputs/VC-DATA-INTEGRITY-O19.spec-text.txt (editorial, untestable)
    # O16, O17: no implementation of proof chains / context validation found: grep of the sources of data-integrity 2.5.0, ecdsa suites, @digitalbazaar/vc 7.3.0, ssi 0.16.0 and trustbloc vc-go 1.3.5 (module download only, not built): untestable

`cases/cid_base.cjs` is Examples 18/19 of Controlled Identifiers 1.0 (JavaScript printed with the specification), copied from an earlier round; it is the text's own code, not counted as a tool.
The result file is `<work>/defectdata/tests/c34.json`.
