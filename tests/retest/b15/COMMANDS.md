# b15 commands (work dir = this directory; TMPDIR=./tmp)
Installs: npm packages in `node/` (@digitalbazaar/did-io 8.x, did-method-key; looked at, they insert '#' themselves and are not a CID 3.4 implementation) and the earlier install
`semweb-audit-scratch/newdefects/new-vc/node/node_modules` (symlinked as `node2/node_modules`; did-url-dereferencer in `dud` -> `newdefects/new-vc/dl/dud`, commit 64bae9c, v0.1.0).
Rust: spruceid/w3c-vc-barcodes (tarball of commit 1a51f90, GitHub API tarball) in `dl/spruce/`, built with `CARGO_HOME=./cargo CARGO_TARGET_DIR=./cargotarget cargo build --tests --jobs 2` (ssi 0.16.0, ssi-di-sd-primitives 0.3.0). I added tests/b15.rs, tests/b15b.rs there and two dev-dependencies.
R = `node --preserve-symlinks --preserve-symlinks-main`, run from `node2/` (cases/ is a symlink to ../cases)

- VC-DATA-INTEGRITY-O14: `cd node; R ../cases/o14_dud.mjs` -> outputs/VC-DATA-INTEGRITY-O14.did-url-dereferencer.txt ; `node ../cases/o14_literal.mjs` -> ...literal-transcription.txt
- VC-DATA-INTEGRITY-O21: `R cases/o21_sd.mjs` -> outputs/VC-DATA-INTEGRITY-O21.ecdsa-sd-2023-digitalbazaar.txt
- VC-DATA-INTEGRITY-O23: `R cases/o23_skolem.mjs` -> ...O23.di-sd-primitives.txt ; Rust: `cargo test --test b15b -- --nocapture` -> ...O23.ssi-di-sd-primitives-rust.txt
- VC-EXTRAS-O17: `cd node; R ../cases/o17_dud.mjs` -> outputs/VC-EXTRAS-O17.did-url-dereferencer.txt
- VC-EXTRAS-O4: `R cases/o4_bsl.mjs` -> outputs/VC-EXTRAS-O4.bsl.txt
- VC-SCHEMA-BARCODES-O16, O22: `cargo test --test b15 -- --nocapture --test-threads 1` -> outputs/VC-SCHEMA-BARCODES-O16-O22.w3c-vc-barcodes-rust.txt
- VC-SCHEMA-BARCODES-O28: untestable (no implementation found: npm, crates, GitHub repo name search, PyPI name `vc-forgery-defense` not found)
- DC-TERMS-O1: `$PY -I cases/dct_run.py` (PY = ext-vocab venv, rdflib 7.6.0, owlrl 7.6.2) -> outputs/DC-TERMS-O1.rdflib-owlrl.txt ;
  `arq --data cases/<schema> --data cases/dct_data.ttl --query cases/dct_q.rq` (Jena 3.13.1) -> outputs/DC-TERMS-O1.arq.txt
