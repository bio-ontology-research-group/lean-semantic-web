/-
JSON-LD 1.1 API, Part 6a: §9 The Application Programming Interface, the parts not already in
the algorithm files: the parameter instance built from the transcribed delegated grammars
(`specRdfParams`), the WebIDL types JsonLdRecord / JsonLdInput / JsonLdContext (§9.1), the
JsonLdProcessor methods compact(), flatten(), toRdf() and fromRdf() with all their steps (§9.1),
and §9.5 HTML Content Algorithms.

Modelling notes.
* "The JSON-LD API uses Promises to represent the result of the various deferred operations":
  a promise is modelled by `Except JsonLdError`; "If an error is detected, the Promise is
  rejected with a JsonLdError" is the `error` case. Step 1 of every method ("Create a new
  Promise promise and return it. The following steps are then deferred.") has no other
  content.
* "implementations do not modify the input parameters": the methods are pure functions.
* expand() (§9.1) is another module's part and enters as the parameter `expandMethod`; the
  built-in document loader ("otherwise, if not specified, the processor's built-in loader is
  used", §9.3) is the parameter `builtinLoader` (it performs HTTP, §9.4.1).
* HTML parsing (§9.5: "as defined in [HTML]") is a parameter: a parsed document is given as its
  Document Base URL and its script elements.
-/
import Owl2Verify.SemWeb.Full.JsonLdRdf.FromRdf
import Owl2Verify.SemWeb.Full.JsonLdRdf.Jcs
import Owl2Verify.SemWeb.Full.JsonLdRdf.WellFormed

namespace Owl2Verify.SemWeb.Full.JsonLdRdf

/-! ## The delegated operations, transcribed -/

/-- The RDF parameters of §8 instantiated with the transcriptions of the documents they cite:
RFC 3987 IRIs, Turtle BLANK_NODE_LABEL, BCP 47 well-formed language tags, RFC 8785 JSON
canonicalisation, the RFC 8259 JSON grammar, and IEEE 754 / ECMAScript number formatting. -/
def specRdfParams : RdfParams where
  isWellFormedIri := isWellFormedIriRfc3987
  isWellFormedBNode := isBlankNodeLabel
  isWellFormedLang := isWellFormedLanguageTag
  canonicalJson := jcsCanonicalJson
  parseJson := parseJsonText
  numFmt := ieeeNumberFormatting

/-! ## §9.1 WebIDL types -/

/-- §9.1 "typedef record<USVString, any> JsonLdRecord": "a map used to contain arbitrary map
entries which are the result of parsing a JSON Object". -/
abbrev JsonLdRecord := JMap

/-- §9.1 "typedef (JsonLdRecord or sequence<JsonLdRecord> or USVString or RemoteDocument)
JsonLdInput": "an input value that may be a JsonLdRecord, a sequence of JsonLdRecords, a
string representing an IRI, which can be dereferenced to retrieve a valid JSON document, or an
already dereferenced RemoteDocument". -/
inductive JsonLdInput where
  | record (r : JsonLdRecord)
  | sequence (rs : List JValue)
  | iri (url : String)
  | remote (d : RemoteDocument)
deriving Inhabited

/-- §9.1 "When the value is a JsonLdRecord or sequence of JsonLdRecords, the values are taken
as their equivalent internal representation values, where a JsonLdRecord is equivalent to a
map, and a sequence of JsonLdRecords is equivalent to an array of maps." -/
def JsonLdInput.ofJValue : JValue → JsonLdInput
  | .obj m => .record m
  | .arr xs => .sequence xs
  | v => .sequence [v]

/-- The internal representation of a record or sequence input. -/
def JsonLdInput.internal? : JsonLdInput → Option JValue
  | .record r => some (.obj r)
  | .sequence rs => some (.arr rs)
  | _ => none

/-- §9.1 "typedef (JsonLdRecord or sequence<(JsonLdRecord or USVString)> or USVString)
JsonLdContext", with the WebIDL default `null`: the context argument as an internal
representation value (a map, an array of maps and strings, a string, or null). -/
abbrev JsonLdContext := JValue

/-- §9.1 JsonLdContext: the value is a map, a string, or an array of maps and strings (or
null). -/
def JsonLdContext.wellTyped (c : JsonLdContext) : Bool :=
  match c with
  | .null | .obj _ | .str _ => true
  | .arr xs => xs.all (fun x => x.isMap || (x.asStr?).isSome)
  | _ => false

/-! ## §9.1 The JsonLdProcessor interface -/

/-- What the methods of §9.1 delegate: the compaction parameters (Context Processing,
relative IRIs), the RDF parameters, the expand() method (another module's part), and the
built-in document loader. -/
structure ApiParams where
  compact : CompactParams
  rdf : RdfParams
  /-- §9.1 expand(): "Expands the given input according to the steps in the Expansion
  algorithm". -/
  expandMethod : JsonLdInput → JsonLdOptions → Except JsonLdError JValue
  /-- "the processor's built-in loader" (§9.3 documentLoader). -/
  builtinLoader : LoadDocumentCallback

/-- The loader in effect: "If the documentLoader option is specified, it is used to dereference
remote documents and contexts" (§9.1), "otherwise ... the processor's built-in loader is used"
(§9.3). -/
def ApiParams.loader (A : ApiParams) (options : JsonLdOptions) : LoadDocumentCallback :=
  options.documentLoader.getD A.builtinLoader

/-- Steps 2–3 of compact() and flatten(): "2. If the provided input is a RemoteDocument,
initialize remote document to input. 3. Otherwise, if the provided input is a string
representing the IRI of a remote document, await and dereference it as remote document using
LoadDocumentCallback, passing input for url, and the extractAllScripts option from options for
extractAllScripts." -/
def remoteDocumentOf (A : ApiParams) (input : JsonLdInput) (options : JsonLdOptions) :
    Except JsonLdError (Option RemoteDocument) :=
  match input with
  | .remote d => .ok (some d)
  | .iri url => do
    let d ← A.loader options url { extractAllScripts := options.extractAllScripts }
    return some d
  | _ => .ok none

/-- §9.1 compact(), steps 1–10. Steps 6–9 are `compactApi`; step 4 calls the expand() method
"using either remote document or input if there is no remote document for input, and options,
with ordered set to false, and extractAllScripts defaulting to false"; step 5 takes the
documentUrl of the remote document; step 8's "IRI of the currently being processed document"
is that documentUrl. The processing mode of IRI Compaction is the option's. The result is the
internal representation; step 10's JSON serialization is `serializeJson`
(`compactMethodJson`). -/
def compactMethod (A : ApiParams) (input : JsonLdInput) (context : JsonLdContext := .null)
    (options : JsonLdOptions := {}) : Except JsonLdError JValue := do
  -- 2. / 3.
  let remote ← remoteDocumentOf A input options
  -- 4.
  let expandedInput ← A.expandMethod
    (match remote with
     | some d => .remote d
     | none => input) { options with ordered := false }
  -- 5. – 9.
  compactApi { A.compact with processingMode := options.processingMode }
    (fun _ => pure expandedInput) .null context options (remote.map (·.documentUrl))

/-- §9.1 compact() step 10: "Resolve the promise with compacted output transforming compacted
output from the internal representation to a JSON serialization." -/
def compactMethodJson (A : ApiParams) (input : JsonLdInput) (context : JsonLdContext := .null)
    (options : JsonLdOptions := {}) : Except JsonLdError String :=
  serializeJson <$> compactMethod A input context options

/-- §9.1 flatten(), steps 1–7: 2./3. remote document; 4. "Set expanded input to the result of
using the expand() method using either remote document or input ..., and options with ordered
set to false"; 5. "Initialize an empty identifier map" (the fresh issuer of `flattening`);
6. "Set flattened output to the result of using the Flattening algorithm, passing expanded
input as element, and the ordered flag from options"; 6.1 "If context is not null, set
flattened output to the result of using the compact() method using flattened output for input,
context, and options. Set the base IRI in active context to the base option from options, if
set; otherwise, if the compactToRelative option is true, to the IRI of the currently being
processed document, if available; otherwise to null." -/
def flattenMethod (A : ApiParams) (input : JsonLdInput) (context : JsonLdContext := .null)
    (options : JsonLdOptions := {}) : Except JsonLdError JValue := do
  -- 2. / 3.
  let remote ← remoteDocumentOf A input options
  -- 4.
  let expandedInput ← A.expandMethod
    (match remote with
     | some d => .remote d
     | none => input) { options with ordered := false }
  -- 5. / 6.
  let flattenedOutput ← flattening expandedInput options.ordered
  -- 6.1
  match context with
  | .null => return flattenedOutput
  | c =>
    compactApi { A.compact with processingMode := options.processingMode }
      (fun v => A.expandMethod (JsonLdInput.ofJValue v) { options with ordered := false })
      flattenedOutput c options (remote.map (·.documentUrl))

/-- §9.1 toRdf(), steps 1–7: "2. Set expanded input to the result of using the expand() method
using input and options with ordered set to false. 3. Create a new RdfDataset dataset. 4.
Create a new map node map. 5. Invoke the Node Map Generation algorithm, passing expanded input
as element and node map. 6. Invoke the Deserialize JSON-LD to RDF Algorithm passing node map,
dataset, and the produceGeneralizedRdf flag from options. 7. Resolve the promise with dataset."
Step 6 does not mention the rdfDirection option, which §8.1 takes as input; it is passed as
well (Observation 18). -/
def toRdfMethod (A : ApiParams) (input : JsonLdInput) (options : JsonLdOptions := {}) :
    Except JsonLdError RdfDataset := do
  let expandedInput ← A.expandMethod input { options with ordered := false }
  toRdfApi A.rdf (fun _ => pure expandedInput) .null options

/-- §9.1 fromRdf(), steps 1–3: "2. Set expanded result to the result of invoking the Serialize
RDF as JSON-LD Algorithm method using dataset and options." -/
def fromRdfMethod (A : ApiParams) (input : RdfDataset) (options : JsonLdOptions := {}) :
    Except JsonLdError JValue :=
  fromRdfApi A.rdf input options

/-! ## §9.5 HTML Content Algorithms -/

/-- A script element of an HTML document, as an HTML parser delivers it: its `id` attribute,
the media type of its `type` attribute (without parameters) and that attribute's `profile`
parameter, and its textContent. -/
structure ScriptElement where
  id : Option String := none
  mediaType : String
  profile : Option String := none
  textContent : String
deriving Repr, Inhabited

/-- §9.5.2: "A JSON-LD script element is a script element within an HTML [HTML] document with
the type attribute set to application/ld+json." -/
def ScriptElement.isJsonLd (e : ScriptElement) : Bool := e.mediaType == "application/ld+json"

/-- An HTML document as far as §9.5 uses it: "the Document Base URL of url, as defined in
[HTML]" and the script elements in document order (HTML parsing is delegated). -/
structure HtmlDocument where
  documentBaseUrl : String
  scripts : List ScriptElement
deriving Repr, Inhabited

/-- §9.5.2 Extract Script Content Algorithm. "The algorithm takes a single required input
variable: source, the textContent of an HTML script element.
1. If source is not a valid JSON document, an invalid script element has been detected, and
   processing is aborted.
2. Return the result of transforming source into the internal representation." -/
def extractScriptContent (parse : String → Option JValue) (source : String) :
    Except JsonLdError JValue :=
  match parse source with
  | some v => .ok v
  | none => .error .invalidScriptElement

/-- Decode a UTF-8 byte sequence (`none` if it is not well-formed UTF-8). -/
def utf8Decode : Nat → List Nat → Option (List Char)
  | 0, _ => none
  | _ + 1, [] => some []
  | fuel + 1, b :: r =>
    let cont (n : Nat) (bs : List Nat) : Option (Nat × List Nat) :=
      if bs.length < n || !(bs.take n).all (fun x => 0x80 ≤ x && x < 0xC0) then none
      else some ((bs.take n).foldl (fun acc x => acc * 64 + (x - 0x80)) 0, bs.drop n)
    let decoded : Option (Nat × List Nat) :=
      if b < 0x80 then some (b, r)
      else if 0xC2 ≤ b && b < 0xE0 then (cont 1 r).map (fun p => ((b - 0xC0) * 64 + p.1, p.2))
      else if 0xE0 ≤ b && b < 0xF0 then
        (cont 2 r).bind (fun p => let v := (b - 0xE0) * 4096 + p.1
          if v < 0x800 || (0xD800 ≤ v && v ≤ 0xDFFF) then none else some (v, p.2))
      else if 0xF0 ≤ b && b < 0xF5 then
        (cont 3 r).bind (fun p => let v := (b - 0xF0) * 262144 + p.1
          if v < 0x10000 || v > 0x10FFFF then none else some (v, p.2))
      else none
    match decoded with
    | none => none
    | some (v, rest) => (utf8Decode fuel rest).map (fun cs => Char.ofNat v :: cs)

/-- Percent-decoding ("after decoding percent encoded sequences", §9.5.1 step 2): every
`%HH` is the octet `HH`, other characters stand for their UTF-8 octets, and the octets are
decoded as UTF-8. -/
def percentDecode (s : String) : Option String :=
  let rec bytes : Nat → List Char → Option (List Nat)
    | 0, _ => none
    | _ + 1, [] => some []
    | fuel + 1, '%' :: a :: b :: r =>
      match hexDigitVal a, hexDigitVal b with
      | some x, some y => (bytes fuel r).map (fun bs => (x * 16 + y) :: bs)
      | _, _ => none
    | fuel + 1, c :: r => (bytes fuel r).map (fun bs => utf8Char c ++ bs)
  match bytes (s.length + 1) s.toList with
  | some bs => (utf8Decode (bs.length + 1) bs).map String.ofList
  | none => none

/-- §9.5.1 Process HTML, the processing step added after step 5 of the LoadDocumentCallback
"if the retrieved resource's Content-Type is either text/html or application/xhtml+xml". Returns
the new documentUrl and document.
1. Set documentUrl to the Document Base URL of url, as defined in [HTML] ...
2. If the url parameter contains a fragment identifier, set source to the textContent of the
   script element in document having an id attribute that matches the fragment identifier,
   after decoding percent encoded sequences. If no such element is found, or the located
   element is not a JSON-LD script element, the promise is rejected with ... loading document
   failed ...
3. Otherwise, if the profile option is specified, set source to the result of transforming the
   textContent of the first script element in document having an type attribute of
   application/ld+json along with the value of the profile option, if found.
4. If source is still undefined and the extractAllScripts option is not present, or false, set
   source to the textContent of the first JSON-LD script element in document. If no such
   element is found ... loading document failed ...
5. If source is defined, set document to the result of the Extract Script Content algorithm,
   using source ...
6. Otherwise, source is undefined. 1. If the extractAllScripts option is not present, or
   false, ... loading document failed ... 2. Otherwise ... Set document to a new empty array.
   For each JSON-LD script element in input: 1. Set source to its textContent. 2. Set script
   content to the result of the Extract Script Content algorithm ... 3. If script content is
   an array, merge it to the end of document. 4. Otherwise, append script content to
   document. -/
def processHtml (parse : String → Option JValue) (url : String) (doc : HtmlDocument)
    (options : LoadDocumentOptions) : Except JsonLdError (String × JValue) := do
  -- 1.
  let documentUrl := doc.documentBaseUrl
  -- 2.
  let source : Option String ←
    match afterChar url '#' with
    | some frag =>
      let fragment := percentDecode frag
      match doc.scripts.find? (fun e => e.id.isSome && e.id == fragment) with
      | some e =>
        if e.isJsonLd then pure (some e.textContent) else throw JsonLdError.loadingDocumentFailed
      | none => throw JsonLdError.loadingDocumentFailed
    | none =>
      -- 3.
      match options.profile with
      | some p =>
        pure ((doc.scripts.find? (fun e => e.isJsonLd && e.profile == some p)).map
          (·.textContent))
      | none => pure none
  -- 4.
  let source : Option String ←
    if source.isNone && !options.extractAllScripts then
      match doc.scripts.find? ScriptElement.isJsonLd with
      | some e => pure (some e.textContent)
      | none => throw JsonLdError.loadingDocumentFailed
    else pure source
  match source with
  -- 5.
  | some s => return (documentUrl, ← extractScriptContent parse s)
  -- 6.
  | none =>
    -- 6.1
    if !options.extractAllScripts then throw JsonLdError.loadingDocumentFailed
    -- 6.2
    let document ← (doc.scripts.filter ScriptElement.isJsonLd).foldlM
      (fun (acc : List JValue) e => do
        let content ← extractScriptContent parse e.textContent
        match content with
        | .arr xs => return acc ++ xs
        | v => return acc ++ [v]) []
    return (documentUrl, .arr document)

end Owl2Verify.SemWeb.Full.JsonLdRdf
