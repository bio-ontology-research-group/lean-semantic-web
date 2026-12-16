# The Multibase Data Format: Lean translation coverage

## Documents

- The Multibase Data Format, IETF Internet-Draft `draft-multiformats-multibase-08`, J. Benet and M. Sporny, 20 August 2023 (expired 21 February 2024). This is a DRAFT, not an RFC; version 08 is the latest listed on https://datatracker.ietf.org/doc/draft-multiformats-multibase/ (fetched 12 Dec 2026). Saved as `$DATA/semweb-audit-scratch/full/multibase/src/draft-multiformats-multibase-08.txt` (datatracker page `datatracker.html`). No errata exist for Internet-Drafts. The whole document is covered.
- RFC 4648, The Base16, Base32, and Base64 Data Encodings, October 2006, https://www.rfc-editor.org/rfc/rfc4648.txt (`src/rfc4648.txt`): the draft's only normative reference; sections 3 to 10 translated as far as the draft uses them.
- `multibase.csv`, https://raw.githubusercontent.com/multiformats/multibase/master/multibase.csv (`src/multibase.csv`, fetched 12 Dec 2026): the draft's Appendix D.1 NOTE calls it "the most up to date place for developers to find the table". Needed for the `M` prefix of test value B.4; all 30 rows recorded.
- The Base58 Encoding Scheme, `draft-msporny-base58-03`, 31 March 2021 (DRAFT, expired), https://www.ietf.org/archive/id/draft-msporny-base58-03.txt (`src/draft-msporny-base58-03.txt`): source of the Base58 Bitcoin alphabet and test vectors, since the multibase draft gives no reference for "Base58 bitcoin".
- Lean: `Owl2Verify/SemWeb/Full/Multibase.lean`, namespace `Owl2Verify.SemWeb.Full.Multibase`. No other module imported, nothing copied (the separate `VcDataIntegrity/Multibase.lean` translates the CID v1.0 multibase section; it was read but not used). No earlier fragment module or audit report exists for this area.

## Summary

- 61 items in the inventory: 46 full, 7 simplified, 2 parameter, 1 omitted, 5 informative.
- 864 lines of Lean in 1 file; 37 theorems, no `example`.
- Main results: all four Appendix B test values and the section 2.1 example are reproduced by the encoder and decoded back (`testB1` to `testB4`, `testB123_decode_draft`, `example21`); every value produced by `encode` has its algorithm recovered from its first byte (`identifies`, the draft's stated purpose); all RFC 4648 section 10 vectors and the base58 draft vectors pass.
- Limits in plain words:
  1. Round trip (decoding what was encoded gives the data back) is checked on sample inputs for every implemented algorithm, not proved for all inputs.
  2. The draft names Base58 only as "Base58 bitcoin"; the alphabet comes from a separate expired draft and the algorithm is the usual whole-number base conversion, not a literal transcription of that draft's (not executable as written) steps.
  3. Rows that exist only in the csv table: z-base-32 and Base58 Flickr alphabets are parameters (no saved document gives them); base45 (RFC 9285) and proquint (arXiv 0901.4016) are implemented from their saved texts, base256emoji is not (its alphabet is in no saved document); the methods for base2, base8, base10 and base36 are inferred from one-word descriptions.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Draft 1 | Introduction ("Given data 'd' encoded into text 's', what base is it encoded with?") | `decode`, `identifies` | informative | Informative; its question is answered by `decode`. |
| Draft 2 | Format "base-encoding-character base-encoded-data" | `encode`, `encodeString`, `decode`, `decodeString` | full | Byte-level value; text is ASCII. |
| Draft 2 | "a single character value that is always the first byte of the data" | `encode`, `encode_head` | full | Observation 2. |
| Draft 2 | "The possible values for this field are provided in The Multibase Algorithm Registry" | `lookup`, `draftRegistry` | full | |
| Draft 2.1 | Example `z2NEpo7TZRRrLZSi2U` for "Hello World!" | `example21` | full | Encode and decode. |
| Draft 3 / RFC 3.1 | "Implementations MUST NOT add line feeds" | `encodeBits`, `rfc4648_rejections` | full | Line feed rejected on decoding as non-alphabet. |
| RFC 3.2 | Padding: "MUST include appropriate pad characters ... unless the specification ... states otherwise" | `BitSpec.pad`, `padCount`, `encodeBits`, `decodeBits` | full | Draft rows state padding per row. |
| RFC 3.3 | "MUST reject the encoded data if it contains characters outside the base alphabet" | `alphabetIndex`, `decodeBits`, `decodeInt` | full | |
| RFC 3.4 | Choosing the alphabet | - | informative | Informative advice. |
| RFC 3.5 | Pad bits "MUST be set to zero by conforming encoders"; decoders "MAY" reject | `encodeBits`, `decodeBits`, `rfc4648_rejections` | full | Decoder rejects (Observation 12). |
| RFC 4 | Base 64 alphabet (Table 1) | `base64Alphabet` | full | |
| RFC 4 | Base 64 encoding process, zero-bit fill, padding cases (1)-(3) | `encodeBits`, `base64Pad`, `rfc4648_base64`, `rfc4648_illustration` | full | |
| RFC 5 | URL and filename safe alphabet (Table 2) | `base64urlAlphabet` | full | |
| RFC 6 | Base 32 alphabet (Table 3), MSB-first bit order, process, padding cases (1)-(5) | `base32Alphabet`, `byteBits`, `encodeBits`, `base32Spec`, `rfc4648_base32` | full | |
| RFC 7 | Extended Hex alphabet (Table 4) | `base32hexAlphabet`, `base32hexSpec`, `rfc4648_base32hex` | full | |
| RFC 8 | Base 16 alphabet (Table 5), case-insensitive, no padding | `base16Alphabet`, `base16Spec`, `rfc4648_base16` | full | |
| RFC 4-8 | Decoding direction | `decodeBits`, `rfc4648_decode` | informative | The sentence is not in the saved RFC (it describes only encoding); the decoder is this translation's inverse, with the checks of 3.2, 3.3, 3.5 and a length check. |
| Draft App. A | Security considerations ("TBD") | - | informative | The section reads "TBD"; no requirement. |
| Draft App. B | Input "Multibase is awesome! \o/" | `testInput` | full | |
| Draft B.1 | Hexadecimal upper-case value | `testB1`, `testB123_decode_draft` | full | |
| Draft B.2 | Base-32 upper-case, no padding value | `testB2`, `testB123_decode_draft` | full | |
| Draft B.3 | Base-58 Bitcoin value | `testB3`, `testB123_decode_draft` | full | |
| Draft B.4 | Base-64 with padding and MIME-encoding value | `testB4`, `testB4_not_in_draft` | full | Prefix `M` is not in Table 1 (Observation 1). |
| Draft App. C | Acknowledgements (empty list) | - | informative | No requirement. |
| Draft D.1 | Row identity, 0x00, "encoder and decoder keeps data unmodified" | `Algorithm.identity`, `encode`, `decode`, `identity_roundtrip` | full | |
| Draft D.1 | Row base16, `f`, Hexadecimal (lowercase) | `Algorithm.base16`, `base16Spec false` | full | |
| Draft D.1 | Row base16upper, `F`, Hexadecimal (uppercase) | `Algorithm.base16upper`, `base16Spec true` | full | |
| Draft D.1 | Row base32, `b`, RFC4648 case-insensitive - no padding | `Algorithm.base32`, `base32Spec false false`, `base32_case_insensitive` | full | Lower-case output inferred from the name (Observation 5). |
| Draft D.1 | Row base32upper, `B`, same text | `Algorithm.base32upper`, `base32Spec true false` | full | |
| Draft D.1 | Row base58btc, `z`, Base58 bitcoin | `Algorithm.base58btc`, `base58btcSpec`, `encodeInt`, `decodeInt` | full | Alphabet and method from the base58 draft (Observation 7). |
| Draft D.1 | Row base64, `m`, RFC4648 no padding | `Algorithm.base64`, `base64NoPad` | full | |
| Draft D.1 | Row base64url, `u`, RFC4648 no padding | `Algorithm.base64url`, `base64urlNoPad` | full | URL alphabet from the name (Observation 5). |
| Draft D.1 | Row base64urlpad, `U`, RFC4648 with padding | `Algorithm.base64urlpad`, `base64urlPad` | full | |
| Draft D.1 | Status column ("default") | `Status.default`, `Entry.status` | full | Term undefined (Observation 13). |
| Draft D.1 | Registry to be created at IANA URI | `draftRegistry`, `lookup`, `draftRegistry_distinct` | full | The initial entries of the registry are `draftRegistry` (Table 1); creating the registry at the IANA URI is administrative. |
| Draft D.1 | NOTE: csv is the most up to date table | `csvRegistry`, `extendedRegistry`, `draft_rows_in_csv` | full | Draft rows all appear in the csv with status final. |
| csv | U+0000 NUL, none, reserved | `csvRegistry` | full | Data; conflicts with the draft's identity row (Observation 6). |
| csv | `0` base2, Binary, experimental | `base2Spec` | simplified | Method inferred (Observation 9). |
| csv | `1` none, reserved | `csvRegistry` | full | Data. |
| csv | `7` base8, Octal, draft | `base8Spec` | simplified | Method inferred (Observation 9). |
| csv | `9` base10, Decimal, draft | `base10Spec` | simplified | Method inferred (Observation 9). |
| csv | `v` base32hex | `base32hexSpec false false` | full | |
| csv | `V` base32hexupper | `base32hexSpec true false` | full | |
| csv | `t` base32hexpad | `base32hexSpec false true` | full | |
| csv | `T` base32hexpadupper | `base32hexSpec true true` | full | |
| csv | `c` base32pad | `base32Spec false true` | full | |
| csv | `C` base32padupper | `base32Spec true true` | full | |
| csv | `h` base32z, z-base-32 | `ExtAlphabets.zbase32` | parameter | Alphabet in no saved document. |
| csv | `k` base36, [0-9a-z] case-insensitive | `base36Spec false` | simplified | Whole-number method inferred. |
| csv | `K` base36upper | `base36Spec true` | simplified | Upper-case alphabet inferred (Observation 10). |
| csv | `R` base45, RFC 9285 | `Algorithm.base45`, `encodeBase45`, `decodeBase45`, `base45Alphabet`, `rfc9285_examples`, `base45_proquint_multibase` | full | RFC 9285 sections 4 and 6 (saved as `rfc9285.txt`): Table 1 alphabet, two bytes to three characters, one byte to two, rejection of characters outside Table 1 and of triplets above 65535; examples 1-4 checked. |
| csv | `Z` base58flickr | `ExtAlphabets.flickr` | parameter | Alphabet in no saved document. |
| csv | `M` base64pad, RFC4648 with padding - MIME encoding | `base64Pad`, `testB4` | full | No line feeds (Observation 8). |
| csv | `p` proquint | `Algorithm.proquint`, `encodeProquint`, `decodeProquint`, `proquint_examples`, `base45_proquint_multibase` | full | arXiv 0901.4016 "Conclusion and Specification" (saved as `proquint-0901.4016.txt`): 16-bit words con-vo-con-vo-con, dashes between words, the twelve printed examples checked; the text gives no encoding of an odd number of bytes (none here) and the optional `0q-` prefix is not produced. |
| csv | `Q` none, reserved | `csvRegistry` | full | Data. |
| csv | `/` none, reserved | `csvRegistry` | full | Data. |
| csv | U+1F680 base256emoji | `csvRegistry` (data only) | omitted | Emoji alphabet not given; multi-byte prefix. |
| Base58 2 | Alphabet and Table 1 mapping | `base58btcAlphabet`, `base58_table` | full | |
| Base58 3 | Encoding algorithm | `encodeInt` | simplified | Whole-number conversion, not step-by-step (Observation 7). |
| Base58 4 | Decoding algorithm, error on unmapped character | `decodeInt` | simplified | As above. |
| Base58 5 | Test vectors | `base58_vectors`, `example21` | full | All three. |

## Validation

- Draft Appendix B: B.1 `testB1`, B.2 `testB2`, B.3 `testB3`, B.4 `testB4` (encoding, exact strings from the draft); decoding of B.1-B.3 with the draft registry `testB123_decode_draft`; B.4 fails with the draft registry and succeeds with the csv-extended one `testB4_not_in_draft`.
- Draft 2.1 example: `example21` (encode and decode).
- RFC 4648 section 10: all 28 vectors for BASE64, BASE32, BASE32-HEX, BASE16 (`rfc4648_base64`, `rfc4648_base32`, `rfc4648_base32hex`, `rfc4648_base16`), decoding of the base64 and base32 ones (`rfc4648_decode`); section 9 illustration (`rfc4648_illustration`); rejection cases for 3.1, 3.2, 3.3, 3.5 (`rfc4648_rejections`).
- Base58 draft section 5: all three vectors (`base58_vectors`, `example21`), Table 1 spot checks (`base58_table`).
- Structural: alphabet well-formedness (`bitSpecs_wf`, `intSpecs_wf`), distinct identifiers in every registry (`draftRegistry_distinct`, `extendedRegistry_distinct`, `csvRegistry_distinct`), draft rows agree with csv (`draft_rows_in_csv`), base32 case-insensitive decoding (`base32_case_insensitive`), round trip of all 21 implemented algorithms with known alphabets on four inputs including leading zero bytes and the empty input (`roundtrip_samples`), parameter behaviour (`ext_unavailable`).
- General theorems: `encode_head` (first byte is the identifier), `identifies` (lookup of the first byte recovers the algorithm, for all data). Axioms: propext, Classical.choice, Quot.sound only.

## Stated claims not proved

- Round trip for all inputs (implicit in "encoder and decoder", and in RFC 4648's canonical encoding): only on samples (`roundtrip_samples`).
- RFC 4648 3.5: with zero pad bits "a canonical encoding is guaranteed" (no two encodings of the same data): not proved.
- RFC 4648 7: base32hex "maintains its sort order when the encoded data is compared bit-wise": not proved.

## Observations

1. "B.4.  Base-64 with padding and MIME-encoding ... MTXVsdGliYXNlIGlzIGF3ZXNvbWUhIFxvLw==" (Appendix B.4, with Appendix D.1 Table 1). The prefix `M` has no row in the draft's registry table, so the draft's own test value cannot be decoded with the draft's registry (`testB4_not_in_draft`); it is `base64pad` in the external csv. Choice: decoding with the draft registry fails; the extended registry adds the csv rows. Rating: narrow (test value), though it is a real inconsistency between the registry and the test values. New.
2. "The encoding algorithm is a single character value that is always the first byte of the data." (Section 2). Character and byte coincide only for ASCII; identity's identifier is the byte 0x00 and the csv's base256emoji prefix is four bytes. Choice: values are byte strings, prefix is one byte. Rating: narrow (ambiguity). New.
3. "provided in The Multibase Algorithm Registry (#mb-registry)" (Section 2): unresolved anchor; the appendix is titled "The Multibase Algorithms Registry". Choice: read as Appendix D.1. Rating: narrow. New.
4. "Table 1: Multihash Algorithms Registry" (Appendix D.1): caption names the wrong registry. Choice: ignored. Rating: narrow. New.
5. "base32 | b | default | RFC4648 case-insensitive - no padding" and the identical text for base32upper; base64 and base64url both "RFC4648 no padding" (Table 1). The Specification column does not tell the rows apart; only the names do. Choice: lower-case alphabet for `b`, RFC 4648 section 5 alphabet for `base64url`. Rating: narrow (ambiguity). New.
6. "identity | 0x00 | default | 8-bit binary" (Table 1) against csv "U+0000, NUL, none, (No base encoding), reserved", the table the draft calls the most up to date. Choice: the draft row is used. Rating: narrow (draft and its referenced table disagree). New.
7. "base58btc | z | default | Base58 bitcoin" (Table 1): no reference given; the only normative reference is RFC 4648, which has no base 58. Alphabet taken from draft-msporny-base58-03, whose step text ("while 'carry' does not equal zero (0x0) after the first iteration", decoding steps 3 and 4 taking carry modulo 58) cannot be run as written; the whole-number conversion was used and checked against that draft's test vectors. Rating: narrow (missing reference). New.
8. "Base-64 with padding and MIME-encoding" (B.4; csv "RFC4648 with padding - MIME encoding"). MIME limits lines to 76 characters, and RFC 4648 3.1 forbids line feeds unless the referring specification "explicitly directs" them. Choice: no line feeds (the test value is too short to tell). Rating: narrow (ambiguity). New.
9. csv "base2, Binary (01010101)", "base8, Octal", "base10, Decimal": the encoding method (bit groups or whole-number conversion, treatment of leading zeros) is not stated. Choice: bit groups for base2 and base8, whole-number conversion for base10. Rating: narrow (table). New.
10. csv "K, base36upper, Base36 [0-9a-z] case-insensitive": the upper-case row lists a lower-case alphabet. Choice: upper-case alphabet for `K`. Rating: narrow (table). New.
11. "RFC4648 case-insensitive" (Table 1): whether a decoder for prefix `b` accepts upper-case data is not said. Choice: decoders of base16 and base32 families accept either case (`base32_case_insensitive`). Rating: narrow (ambiguity). New.
12. RFC 4648 3.5: "decoders MAY chose to reject an encoding if the pad bits have not been set to zero. The specification referring to this may mandate a specific behaviour." The draft does not. Choice: reject. Rating: none.
13. "Status | default" (Table 1): the status value is not defined; the csv uses final, draft, experimental, reserved. Choice: recorded as data. Rating: narrow. New.
