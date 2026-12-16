import Owl2Verify.SemWeb.Full.JsonLdExtras.CborAlgo
/-!
  Owl2Verify.SemWeb.Full.JsonLdExtras.CborChecks

  CBOR-LD 1.0: checks.  The document has no worked encoding example; checked here are its
  tables and processing-model examples, the CBOR examples of RFC 8949 Appendix A for the data
  layer (§6), each codec on sample values, and a complete encode / decode round trip of a
  small document through §7.1.1 and §7.1.2 with semantic compression, a registry dictionary
  and three codecs.  Some checks exhibit the observations recorded in the coverage file.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExtras.Cbor.Checks

open Owl2Verify.SemWeb.Full.JsonLdExtras
open Owl2Verify.SemWeb.Full.JsonLdExtras.Cbor

def s (x : String) : Json := .str x
def o (kvs : List (String × Json)) : Json := .obj kvs

/-! ## CBOR (RFC 8949 Appendix A) and §6 -/

theorem rfc8949_ints :
    (Cbor.uint 0).encode = [0x00] ∧ (Cbor.uint 23).encode = [0x17] ∧
    (Cbor.uint 24).encode = [0x18, 0x18] ∧ (Cbor.uint 100).encode = [0x18, 0x64] ∧
    (Cbor.uint 1000).encode = [0x19, 0x03, 0xe8] ∧
    (Cbor.uint 1000000).encode = [0x1a, 0x00, 0x0f, 0x42, 0x40] ∧
    (Cbor.nint 0).encode = [0x20] ∧ (Cbor.nint 99).encode = [0x38, 0x63] ∧
    (Cbor.text "a").encode = [0x61, 0x61] ∧
    (Cbor.arr [.uint 1, .uint 2, .uint 3]).encode = [0x83, 0x01, 0x02, 0x03] ∧
    (Cbor.map [(.text "a", .uint 1)]).encode = [0xa1, 0x61, 0x61, 0x01] ∧
    (Cbor.text "ü").encode = [0x62, 0xc3, 0xbc] := by decide +kernel

/-- RFC 8949 Appendix A floats, decoded exactly (§6.1): 1.0, 1.5, 65504.0, 100000.0,
5.960464477539063e-8 (smallest half subnormal), -4.0; infinity and NaN are errors. -/
theorem rfc8949_floats :
    floatOf 16 0x3c00 = some ⟨1, 0⟩ ∧ floatOf 16 0x3e00 = some ⟨15, -1⟩ ∧
    floatOf 16 0x7bff = some ⟨65504, 0⟩ ∧ floatOf 32 0x47c35000 = some ⟨1, 5⟩ ∧
    floatOf 16 0x0001 = some ⟨59604644775390625, -24⟩ ∧ floatOf 16 0xc400 = some ⟨-4, 0⟩ ∧
    floatOf 16 0x7c00 = none ∧ floatOf 16 0x7e00 = none := by decide +kernel

/-- §6.2 "1.5 is represented in a 16-bit floating-point value"; safe integers are integers;
-2^53 is not a safe integer and becomes a float. -/
theorem serialize_numbers :
    (serializeIR (fun _ => 0) (.num ⟨15, -1⟩)).encode = [0xf9, 0x3e, 0x00] ∧
    (serializeIR (fun _ => 0) (.num ⟨-100, 0⟩)).encode = [0x38, 0x63] ∧
    (serializeIR (fun _ => 0) (.num (Num.ofInt (-9007199254740992)))).encode =
      [0xfa, 0xda, 0x00, 0x00, 0x00] ∧
    (serializeIR (fun _ => 0) (.num ⟨9007199254740991, 0⟩)).encode =
      [0x1b, 0x00, 0x1f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] := by decide +kernel

/-- §6.1: simple values 20/21/22; a tag or another simple value is not representable. -/
theorem parse_items :
    (match parseItem (.arr [.simple 20, .simple 21, .simple 22, .nint 9]) with
     | .ok v => IR.beq v (.arr [.bool false, .bool true, .null, IR.int (-10)])
     | .error _ => false) = true ∧
    (match parseItem (.tag 1 (.uint 0)) with | .error .notRepresentable => true | _ => false) = true ∧
    (match parseItem (.simple 23) with | .error .notRepresentable => true | _ => false) = true := by
  decide +kernel

/-! ## §5, §7.6 tags and registry -/

/-- §7.6.1 the prefix `0xD9CB1D82` followed by the registry entry id; §7.6.2 reads it back. -/
theorem tag_structure :
    tagPrefix 1 = [0xD9, 0xCB, 0x1D, 0x82, 0x01] ∧
    tagPrefix 1000 = [0xD9, 0xCB, 0x1D, 0x82, 0x19, 0x03, 0xe8] ∧
    (match getRegistryEntryId (tagPrefix 1000 ++ (Cbor.map []).encode) with
     | .ok (1000, .map []) => true | _ => false) = true ∧
    (match getRegistryEntryId ([0xD9, 0xCB, 0x1E, 0x82, 0x01, 0xa0]) with
     | .error .ERR_NON_CBOR_LD_TAG => true | _ => false) = true ∧
    (match getRegistryEntryId ([0xD9, 0xCB, 0x1D, 0x81, 0x01]) with
     | .error .ERR_INVALID_PAYLOAD_STRUCTURE => true | _ => false) = true := by
  decide +kernel

/-- §5.1.1 ranges. -/
theorem ranges :
    regRange 0 = .reserved ∧ regRange 255 = .reserved ∧ regRange 256 = .specificationRequired ∧
    regRange 65535 = .specificationRequired ∧ regRange 65536 = .firstComeFirstServed := by
  decide

/-- §5.1.1 registration requests: a range 256–65,535 request needs an acceptable SDO document,
a range 65,536+ request does not, a reserved ID cannot be requested, and the file is named by the
ID. -/
theorem registration_requests :
    RegistrationRequest.Ok (fun _ => True) ⟨300, "u", true, "300.yml", some "RFC 1"⟩ ∧
    ¬ RegistrationRequest.Ok (fun _ => True) ⟨300, "u", true, "300.yml", none⟩ ∧
    RegistrationRequest.Ok (fun _ => False) ⟨70000, "u", true, "70000.yml", none⟩ ∧
    ¬ RegistrationRequest.Ok (fun _ => True) ⟨10, "u", true, "10.yml", some "x"⟩ ∧
    ¬ RegistrationRequest.Ok (fun _ => True) ⟨70000, "u", true, "7.yml", none⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [RegistrationRequest.Ok, regRange] <;> decide

/-- §7.5.4.1 / §7.5.5.1 with an explicit `Date.parse`: the delegated parser is an argument. -/
theorem date_parse_parameter :
    (match encodeXsdDateWith (fun _ => some 86400000) (.str "x") with
     | some (.str "x") => true | _ => false) = true ∧
    (encodeXsdDateTimeWith (fun _ => none) (.str "xTx")).isNone = true := by
  decide +kernel

/-- §4.2.2-§4.2.3 Examples 1-2: the default model; semantic compression off with one codec. -/
theorem processing_models :
    effectiveModel none = (true, defaultCodecs) ∧
    effectiveModel (some ⟨some false, some [("http://www.w3.org/2001/XMLSchema#dateTime", "xsd-date-time")]⟩)
      = (false, [("http://www.w3.org/2001/XMLSchema#dateTime", "xsd-date-time")]) ∧
    effectiveModel (some ⟨none, none⟩) = (true, []) := by decide

/-! ## §7.5 codecs -/

theorem base_encodings :
    b58encode [0, 0, 1] = "112" ∧ b58decode "112" = some [0, 0, 1] ∧
    b58encode [0x61] = "2g" ∧ b58decode "2g" = some [0x61] ∧
    b64encode b64Std true [77, 97, 110] = "TWFu" ∧ b64encode b64Std true [77, 97] = "TWE=" ∧
    b64encode b64Std true [77] = "TQ==" ∧ b64decode b64Std true "TWE=" = some [77, 97] ∧
    b64encode b64Url false [0xfb, 0xff] = "-_8" ∧ b64decode b64Url false "-_8" = some [0xfb, 0xff] := by
  decide +kernel

def anyUrl (x : String) : Bool := hasPrefix "http" x || hasPrefix "urn:" x || hasPrefix "did:" x || hasPrefix "data:" x

/-- Round trip of a URL through Encode URL and the URL decoder. -/
def urlRT (x : String) : Bool :=
  match encodeUrl anyUrl [] (.str x) with
  | .ok (some e) => match decodeUrl [] e with
    | .ok (some (.str y)) => decide (x = y)
    | _ => false
  | _ => false

/-- §7.5.3: the five sub-codecs on samples, and their round trips. -/
theorem url_codec :
    (match encodeUrl anyUrl [] (.str "https://example.com/a") with
     | .ok (some e) => IR.beq e (.arr [IR.int 2, .str "example.com/a"]) | _ => false) = true ∧
    (match encodeUrl anyUrl [] (.str "urn:uuid:550e8400-e29b-41d4-a716-446655440000") with
     | .ok (some (.arr [_, .bytes bs])) => bs.length = 16 && bs.head? = some 0x55 | _ => false) = true ∧
    urlRT "https://example.com/a" = true ∧ urlRT "http://example.com/" = true ∧
    urlRT "urn:uuid:550e8400-e29b-41d4-a716-446655440000" = true ∧
    urlRT "urn:uuid:550E8400-E29B-41D4-A716-446655440000" = true ∧
    urlRT "data:text/plain;base64,SGVsbG8=" = true ∧ urlRT "data:,Hello" = true ∧
    urlRT "did:key:z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK" = true ∧
    urlRT "did:key:z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK#z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK" = true ∧
    (match encodeUrl anyUrl [("Person", 100)] (.str "Person") with
     | .ok (some e) => IR.beq e (IR.int 100) | _ => false) = true := by
  decide +kernel

/-- Observation 12: a URL whose remainder after the prefix contains `:` (a port) is not
compressed; a lower-case `urn:uuid:` value that is not a UUID makes encoding
fail. -/
theorem url_codec_edges :
    (match encodeUrl anyUrl [] (.str "https://example.com:8443/a") with
     | .ok none => true | _ => false) = true ∧
    (match encodeUrl anyUrl [] (.str "urn:uuid:not-a-uuid") with
     | .error .invalidUuid => true | _ => false) = true := by
  decide +kernel

/-- §7.5.4 XSD Date: 2022-08-08 is 1659916800 s after the epoch, 1969-12-31 is -86400; a date
with a time zone does not parse (ECMAScript date-only forms take none) and is kept. -/
theorem xsd_date :
    (match encodeXsdDate 0 (.str "2022-08-08") with
     | some e => IR.beq e (IR.int 1659916800) | none => false) = true ∧
    (match encodeXsdDate 0 (.str "1969-12-31") with
     | some e => IR.beq e (IR.int (-86400)) | none => false) = true ∧
    (match decodeXsdDate (IR.int 1659916800) with
     | some e => IR.beq e (.str "2022-08-08") | none => false) = true ∧
    (encodeXsdDate 0 (.str "2022-08-08Z")).isNone = true ∧
    (match encodeXsdDate 0 (.str "2022-08") with
     | some e => IR.beq e (.str "2022-08") | none => false) = true := by
  decide +kernel

/-- §7.5.5 XSD DateTime: second precision gives an integer and decodes back; millisecond
precision gives `[seconds, milliseconds]`, which the decoder as written turns into the number
1659960000123 rather than the date-time string (Observation 10); the intended decoder gives
the string back. -/
theorem xsd_datetime :
    (match encodeXsdDateTime 0 (.str "2022-08-08T12:00:00Z") with
     | some e => IR.beq e (IR.int 1659960000) | none => false) = true ∧
    (match decodeXsdDateTime (IR.int 1659960000) with
     | some e => IR.beq e (.str "2022-08-08T12:00:00Z") | none => false) = true ∧
    (match encodeXsdDateTime 0 (.str "2022-08-08T12:00:00.123Z") with
     | some e => IR.beq e (.arr [IR.int 1659960000, IR.int 123]) | none => false) = true ∧
    (match decodeXsdDateTime (.arr [IR.int 1659960000, IR.int 123]) with
     | some e => IR.beq e (IR.int 1659960000123) | none => false) = true ∧
    (match decodeXsdDateTimeIntended (.arr [IR.int 1659960000, IR.int 123]) with
     | some e => IR.beq e (.str "2022-08-08T12:00:00.123Z") | none => false) = true ∧
    (match encodeXsdDateTime 0 (.str "2022-08-08T14:00:00+02:00") with
     | some e => IR.beq e (.str "2022-08-08T14:00:00+02:00") | none => false) = true := by
  decide +kernel

/-- §7.5.6 Multibase: `z`, `u`, `M` round trips. -/
theorem multibase :
    (match encodeMultibase (.str "z2g") with
     | some e => match decodeMultibase e with | some d => IR.beq d (.str "z2g") | none => false
     | none => false) = true ∧
    (match encodeMultibase (.str "u-_8") with
     | some e => IR.beq e (.bytes [0x75, 0xfb, 0xff]) | none => false) = true ∧
    (match encodeMultibase (.str "MTWE=") with
     | some e => match decodeMultibase e with | some d => IR.beq d (.str "MTWE=") | none => false
     | none => false) = true ∧
    (encodeMultibase (.str "fabc")).isNone = true := by
  decide +kernel

/-! ## §7.1 end to end -/

def ctxUrl : String := "https://example.org/ctx"

def ctxDoc : Json := o [("@context", o [
  ("name", s "https://schema.org/name"),
  ("Person", s "https://schema.org/Person"),
  ("knows", o [("@id", s "https://schema.org/knows"), ("@type", s "@id")]),
  ("born", o [("@id", s "https://schema.org/birthDate"),
              ("@type", s "http://www.w3.org/2001/XMLSchema#date")])])]

def env : Env where
  fetch u := if u = ctxUrl then some (IR.ofJson ctxDoc) else none
  isUrl := anyUrl
  tz := 0
  rd := fun _ => 0
  registry := [⟨100, "test", .tables [("context", [(ctxUrl, 32768)])], none, true⟩,
               ⟨70000, "no semantic compression", .tables [], some ⟨some false, none⟩, true⟩]
  callerTable := []
  userEncode := fun _ _ => none
  userDecode := fun _ _ => none

def doc : Json := o [("@context", s ctxUrl), ("@type", s "Person"), ("name", s "Alice"),
  ("knows", s "https://example.org/bob"), ("born", s "2000-01-02")]

/-- The registry of the checks is well formed. -/
theorem env_registry_wf : RegistryWF env.registry := by decide

/-- Compression (§3, §7.2.5): terms of the context sorted (`Person`, `born`, `knows`, `name`)
get 100, 102, 104, 106; the context URL is replaced by its registry dictionary integer; `@type`
`Person` by its term id; `born` by the xsd:date codec's seconds; `knows` by the URL codec. -/
theorem compressed_form :
    (match convertDocument env (initConversion { emptyState .compression 100 with
        typeTable := [("context", [(ctxUrl, 32768)])], codecs := defaultCodecs }) (IR.ofJson doc) with
     | .ok (_, out) => IR.beq out (.map [(IR.int 0, IR.int 32768), (IR.int 2, IR.int 100),
         (IR.int 102, IR.int 946771200), (IR.int 104, .arr [IR.int 2, .str "example.org/bob"]),
         (IR.int 106, .str "Alice")])
     | .error _ => false) = true := by
  decide +kernel

/-- §7.1.1 then §7.1.2: the document comes back (keys in the decoder's order: `@context`,
then terms sorted). -/
theorem roundTrip_semantic :
    (match encodeCborLd env [("context", [(ctxUrl, 32768)])] 100 doc with
     | .ok bs => match decodeCborLd env bs with
       | .ok j => Json.beq j (o [("@context", s ctxUrl), ("@type", s "Person"),
           ("born", s "2000-01-02"), ("knows", s "https://example.org/bob"), ("name", s "Alice")])
       | .error _ => false
     | .error _ => false) = true := by
  decide +kernel

/-- Without semantic compression the payload is the plain CBOR of the document. -/
theorem roundTrip_plain :
    (match encodeCborLd env [] 70000 doc with
     | .ok bs => (bs.take 4 == [0xD9, 0xCB, 0x1D, 0x82]) && match decodeCborLd env bs with
       | .ok j => Json.beq j doc
       | .error _ => false
     | .error _ => false) = true := by
  decide +kernel

/-- §7.3.5: redefining a protected term in an embedded context is
`ERR_PROTECTED_TERM_REDEFINITION`; Observation 15: `"@protected": false` still protects. -/
theorem protected_terms :
    (match updateTermMap env (initConversion (emptyState .compression 100))
        [("a", [("@id", .str "x:a"), ("protected", .bool true)])]
        (.map [(.str "a", .str "x:b")]) false false with
     | .error .ERR_PROTECTED_TERM_REDEFINITION => true | _ => false) = true ∧
    (match addContext env 4 (initConversion (emptyState .compression 100))
        [("@protected", .bool false), ("a", .str "x:a")] none with
     | .ok (_, e) => (e.termMap.lookup "a").bind (fun d => tdGet d "protected") |>.any
         (fun v => IR.beq v (.bool true))
     | .error _ => false) = true := by
  decide +kernel

/-- Observation 11: an integer value of a byte-encoded type collides with the registry
dictionary: with an `xsd:date` dictionary mapping "2000-01-02" to 5, the integer 5 is encoded
as the byte string [5], which decodes to "2000-01-02". -/
theorem integer_collision :
    let st := { initConversion (emptyState .compression 100) with
      typeTable := [("http://www.w3.org/2001/XMLSchema#date", [("2000-01-02", 5)])],
      reverseTypeTable := [("http://www.w3.org/2001/XMLSchema#date", [(5, "2000-01-02")])] }
    let ti : TermInfo := ⟨"born", .str "born", false, []⟩
    (match encodeValue env st ti (some "http://www.w3.org/2001/XMLSchema#date") (IR.int 5) with
     | .ok e => IR.beq e (.bytes [5]) && (match decodeValue env st ti
         (some "http://www.w3.org/2001/XMLSchema#date") e with
         | .ok (some d) => IR.beq d (.str "2000-01-02")
         | _ => false)
     | .error _ => false) = true := by
  decide +kernel

/-- §7.4.1 the keywords map: even numbers 0..54, `@context` ↦ 0. -/
theorem keywords :
    keywordsMap.length = 28 ∧ keywordsMap.all (fun p => p.2 % 2 = 0) = true ∧
    keywordsMap.lookup "@context" = some 0 ∧ keywordsMap.lookup "@propagate" = some 54 := by
  decide

end Owl2Verify.SemWeb.Full.JsonLdExtras.Cbor.Checks
