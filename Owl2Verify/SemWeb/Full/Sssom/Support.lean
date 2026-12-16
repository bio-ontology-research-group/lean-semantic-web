import Owl2Verify.SemWeb.Full.Sssom.TsvExamples
import Owl2Verify.SemWeb.Full.Sssom.Rdf
/-!
  Owl2Verify.SemWeb.Full.Sssom.Support

  Requirements on implementations and on the serialisation choices of SSSOM:

  * spec-formats: "Implementations MUST support the SSSOM/TSV format" (`SupportsTsv`);
  * spec-support: the Mapping Sameness Identifier (a proposed standard of its own, a parameter);
  * the confidence guidance: defaults of 1.0 for missing confidences;
  * the typed-extension checks of the type-hint table on value texts (`typeHintLexOk`), with
    `xsd:double` lexical forms including exponents (`parseDouble`);
  * SSSOM/RDF: prefix declarations of the concrete syntax (`RdfDoc`), identifiers written as
    CURIEs (`termText`), the propagated form for generic RDF applications (`toRdfFor`), and a
    reader that also reads back `xsd:double` values, extension definitions and extension
    values (`fromRdfFull`).
-/

namespace Owl2Verify.SemWeb.Full.Sssom

/-! ## spec-formats: supporting SSSOM/TSV -/

/-- An SSSOM implementation, as far as the specification constrains it: a SSSOM/TSV reader and
writer, and optionally a way to obtain the Mapping Sameness Identifier of a record. -/
structure Implementation where
  readTsv : List Char → Option MappingSet
  writeTsv : MappingSet → List Char
  msi : Option (MappingSet → Rec → String) := none

/-- spec-formats: "Implementations MUST support the SSSOM/TSV format." "Support" is not
defined; read as: the implementation reads SSSOM/TSV files as the format specifies (the
reader of `TsvRead`, for the YAML parser and reading options the implementation uses), and
writes every set it read as a file that reads back to the same set. -/
def SupportsTsv (yaml : YamlParser) (o : ReadOpts) (I : Implementation) : Prop :=
  (∀ t, I.readTsv t = readTsvL yaml o t) ∧
  (∀ t ms, readTsvL yaml o t = some ms → readTsvL yaml o (I.writeTsv ms) = some ms)

/-- The reference implementation: the reader of `TsvRead` and the canonical writer. -/
def refImpl (yaml : YamlParser) (o : ReadOpts) : Implementation :=
  { readTsv := readTsvL yaml o, writeTsv := writeCanonicalL }

/-- The FOODON example round-trips through the reference implementation. -/
theorem foodon_roundtrip :
    (readTsvL refYaml {} foodonTsv).bind (fun ms => readTsvL refYaml {} ((refImpl refYaml {}).writeTsv ms)) =
      readTsvL refYaml {} foodonTsv := by
  have h := foodon_canonical
  cases hr : readTsvL refYaml {} foodonTsv with
  | none => rfl
  | some ms =>
    rw [hr] at h
    simp only [Option.map_some, Option.some.injEq] at h
    simp [refImpl, h, hr]

/-! ## spec-support: the Mapping Sameness Identifier -/

/-- The Mapping Sameness Identifier of a record in a set, as the proposed MSI standard defines
it (a parameter: the standard is a separate one). -/
abbrev MsiStandard := MappingSet → Rec → String

/-- spec-support: "implementations SHOULD offer a way to obtain the Mapping Sameness
Identifier for a given SSSOM mapping record". -/
def OffersMsi (msi : MsiStandard) (I : Implementation) : Prop :=
  ∃ f, I.msi = some f ∧ ∀ ms r, f ms r = msi ms r

theorem offersMsi_of (msi : MsiStandard) (I : Implementation) : OffersMsi msi { I with msi := some msi } :=
  ⟨msi, rfl, fun _ _ => rfl⟩

/-! ## Confidence defaults -/

/-- The four defaults of the confidence guide: "confidence estimation algorithms should
consider the confidence of a semantic mapping to be 1.0 by default", "... of a negative
semantic mapping to be 1.0 by default", "... the registry confidence in a mapping set to be
1.0 by default"; the mapping set confidence likewise (`mapping_set_confidence`). -/
def ConfidenceDefaults (conf : Rec → Slot → Dec) : Prop :=
  ∀ r, r.get .confidence = [] → conf r .confidence = ⟨1, 0⟩ ∧
    (r.get .mapping_set_confidence = [] → conf r .mapping_set_confidence = ⟨1, 0⟩) ∧
    (r.get .registry_confidence = [] → conf r .registry_confidence = ⟨1, 0⟩)

theorem confidenceOrDefault_defaults : ConfidenceDefaults confidenceOrDefault := by
  intro r h
  refine ⟨by simp [confidenceOrDefault, h], fun h2 => by simp [confidenceOrDefault, h2],
    fun h3 => by simp [confidenceOrDefault, h3]⟩

/-- The guide's cases: a positive mapping without confidence, a negated one (`Not`), a
reference without registry confidence: 1.0; a stated value is kept. -/
example :
    confidenceOrDefault { slots := [(.predicate_id, [.ref "skos:exactMatch"])] } .confidence = ⟨1, 0⟩ ∧
    confidenceOrDefault { slots := [(.predicate_modifier, [.enum "Not"])] } .confidence = ⟨1, 0⟩ ∧
    confidenceOrDefault { slots := [(.mapping_set_id, [.uri "https://example.org/s"])] } .registry_confidence = ⟨1, 0⟩ ∧
    confidenceOrDefault { slots := [(.confidence, [.num ⟨65, 2⟩])] } .confidence = ⟨65, 2⟩ := by decide +kernel

/-! ## Typed extensions: the checks of the type-hint table -/

/-- An optional sign. -/
def splitSign : List Char → Bool × List Char
  | '-' :: r => (true, r)
  | '+' :: r => (false, r)
  | r => (false, r)

/-- `xsd:double` / `xsd:float` lexical forms as decimals: a decimal mantissa and an optional
exponent `E` / `e` (the special values `INF`, `-INF`, `NaN` are not decimals). -/
def parseDouble (l : List Char) : Option Dec :=
  let parts := match splitFirst 'E' l with
    | some p => some p
    | none => splitFirst 'e' l
  match parts with
  | none => parseDec l
  | some (m, e) =>
    match parseDec m, splitSign e with
    | some d, (neg, ds) =>
      match parseNat ds with
      | some n => if neg then some ⟨d.mant, d.exp + n⟩ else some ⟨d.mant * (10 : Int) ^ n, d.exp⟩
      | none => none
    | none, _ => none

example : parseDouble (toL "9.5E-1") = some ⟨95, 2⟩ ∧ parseDouble (toL "1.0E0") = some ⟨10, 1⟩ ∧
    parseDouble (toL "2e3") = some ⟨2000, 0⟩ ∧ parseDouble (toL "0.95") = some ⟨95, 2⟩ ∧
    parseDouble (toL "1.5E") = none := by decide +kernel

/-- Exactly `n` digits, as a number. -/
def digitsN (n : Nat) (l : List Char) : Option Nat := if l.length = n then parseNat l else none

/-- A time zone designator: `Z` or `+hh:mm` / `-hh:mm`. -/
def tzOk : List Char → Bool
  | ['Z'] => true
  | [s, h1, h2, ':', m1, m2] =>
    (s == '+' || s == '-') && (match digitsN 2 [h1, h2], digitsN 2 [m1, m2] with
      | some h, some m => h ≤ 14 && m ≤ 59
      | _, _ => false)
  | _ => false

/-- "a date and time value in the ISO 8601 format (yyyy-mm-ddThh:mm:ssTZ)". -/
def dateTimeLexOk (l : List Char) : Bool :=
  match splitFirst 'T' l with
  | none => false
  | some (d, t) =>
    (parseDate d).isSome &&
    (match t with
     | h1 :: h2 :: ':' :: m1 :: m2 :: ':' :: s1 :: s2 :: tz =>
       (match digitsN 2 [h1, h2], digitsN 2 [m1, m2], digitsN 2 [s1, s2] with
        | some h, some m, some s => h ≤ 23 && m ≤ 59 && s ≤ 59
        | _, _, _ => false) && tzOk tz
     | _ => false)

/-- The checks of the table "Further restrictions for typed defined extensions", on the
value as written: integer, floating number, `true` / `false`, ISO 8601 date, ISO 8601 date and
time; other type hints (including `xsd:string`) impose nothing. -/
def typeHintLexOk (hint : String) (v : String) : Bool :=
  if hint == "http://www.w3.org/2001/XMLSchema#integer" then (parseNat (splitSign (toL v)).2).isSome
  else if hint == "http://www.w3.org/2001/XMLSchema#double" then (parseDouble (toL v)).isSome
  else if hint == "http://www.w3.org/2001/XMLSchema#boolean" then v == "true" || v == "false"
  else if hint == "http://www.w3.org/2001/XMLSchema#date" then (parseDate (toL v)).isSome
  else if hint == "http://www.w3.org/2001/XMLSchema#dateTime" then dateTimeLexOk (toL v)
  else true

example :
    typeHintLexOk (xsd "integer") "-42" = true ∧ typeHintLexOk (xsd "integer") "4.2" = false ∧
    typeHintLexOk (xsd "double") "1.5E3" = true ∧ typeHintLexOk (xsd "double") "abc" = false ∧
    typeHintLexOk (xsd "boolean") "true" = true ∧ typeHintLexOk (xsd "boolean") "yes" = false ∧
    typeHintLexOk (xsd "date") "2025-07-14" = true ∧ typeHintLexOk (xsd "date") "2025-02-30" = false ∧
    typeHintLexOk (xsd "dateTime") "2025-07-14T10:20:30Z" = true ∧
    typeHintLexOk (xsd "dateTime") "2025-07-14T10:20:30+02:00" = true ∧
    typeHintLexOk (xsd "dateTime") "2025-07-14 10:20:30" = false ∧
    typeHintLexOk (xsd "string") "anything" = true := by decide +kernel

/-! ## SSSOM/RDF: prefix declarations and CURIEs -/

/-- An RDF document: the prefix declarations of the concrete syntax (`@prefix` in Turtle,
`xmlns` in RDF/XML) and the graph. -/
structure RdfDoc where
  prefixes : PrefixMap
  triples : List Triple

/-- The writer: for a file intended to be convertible back to SSSOM/TSV, the prefixes of the
CURIE map are declared; otherwise none are needed. -/
def toRdfDoc (convertible : Bool) (ms : MappingSet) : RdfDoc :=
  ⟨if convertible then ms.curieMap else [], toRdf ms⟩

/-- RDF, "Serialisations of identifiers": "If the serialisation is intended to be convertible
back to another SSSOM format ... implementations MUST declare all the prefixes found in the
CURIE map". -/
def RdfDeclaresCurieMap (W : Bool → MappingSet → RdfDoc) : Prop :=
  ∀ ms, ∀ p ∈ ms.curieMap, p ∈ (W true ms).prefixes

theorem toRdfDoc_declares : RdfDeclaresCurieMap toRdfDoc := by
  intro ms p hp; simpa [toRdfDoc] using hp

/-- The text of a term in the concrete syntax: an IRI as a CURIE with a declared prefix when
one applies, else in angle brackets; a literal with its datatype. -/
def termText (pm : PrefixMap) : Term → String
  | .iri v => match contract pm v with
    | some c => c
    | none => "<" ++ v ++ ">"
  | .bnode n => "_:b" ++ String.ofList (natDigits n)
  | .lit lex dt => "\"" ++ lex ++ "\"^^" ++ (match contract pm dt with
    | some c => c
    | none => "<" ++ dt ++ ">")

/-- "... and SHOULD serialise all identifiers as CURIEs using said declared prefixes": every
IRI that a declared prefix covers is written as that CURIE. -/
def RdfWritesCuries (text : PrefixMap → Term → String) : Prop :=
  ∀ pm v c, contract pm v = some c → text pm (.iri v) = c

theorem termText_curies : RdfWritesCuries termText := by
  intro pm v c h; simp [termText, h]

/-- The example set: its identifiers are written with the declared prefixes and the CURIEs
expand back to the IRIs. -/
example :
    (readTsvL refYaml {} rdfExampleTsv).map (fun ms =>
      let d := toRdfDoc true ms
      (termText d.prefixes (.iri "http://purl.obolibrary.org/obo/FOODON_00002473"),
       termText d.prefixes (.iri "https://kewl-foodie.inc/food/F001"),
       expandCurie d.prefixes "FOODON:00002473")) =
    some ("FOODON:00002473", "KF_FOOD:F001", some "http://purl.obolibrary.org/obo/FOODON_00002473") := by
  decide +kernel

/-! ## SSSOM/RDF: the propagated form for generic RDF applications -/

/-- The writer with the intended use: for generic, non-SSSOM-aware RDF applications the
propagated form. -/
def toRdfFor (generic : Bool) (ms : MappingSet) : List Triple :=
  toRdf (if generic then propagate ms else ms)

/-- RDF, "Propagation and condensation": "if the RDF file is intended to be used by generic,
non-SSSOM-aware RDF applications, then implementations SHOULD serialise propagatable slots in
their propagated form". -/
def RdfGenericPropagated (W : Bool → MappingSet → List Triple) : Prop :=
  ∀ ms, W true ms = toRdf (propagate ms)

theorem toRdfFor_generic : RdfGenericPropagated toRdfFor := fun _ => rfl

/-- The example: the condensed set written for generic applications gives the propagated
graph of the page (with the `ExtensionDefinition` type triple, see `rdf_example`). -/
example :
    (readTsvL refYaml {} rdfExampleTsv).map (fun ms => sameGraph (toRdfFor true (condense ms))
      ((.bnode 2, rdfType, .iri (sssomIri "ExtensionDefinition")) :: rdfExampleGraph)) = some true := by
  decide +kernel

/-! ## SSSOM/RDF: reading doubles and extensions back -/

/-- One value of a standard slot, with `xsd:double` literals read back. -/
def atomOfTermFull (o : RdfReadOpts) (s : Slot) (t : Term) : Option Atom :=
  match s.range, t with
  | .double, .lit lex dt => if dt == xsd "double" then (parseDouble (toL lex)).map Atom.num else none
  | _, _ => atomOfTerm o s t

/-- The standard slots of a class read from a node (as `readSlots`, with doubles). -/
def readSlotsFull (o : RdfReadOpts) (g : List Triple) (c : Cls) (node : Term) (skip : List Slot) : Rec :=
  { slots := (c.slots.filter fun s => !skip.contains s && !(match s.range with | .cls _ => true | _ => false)).filterMap
      fun s => match (objectsOf g node (slotPredicate s)).filterMap (atomOfTermFull o s) with
        | [] => none
        | vs => some (s, vs) }

/-- The lexical form of a literal or the IRI of a named resource. -/
def termValue : Term → Option String
  | .iri v => some v
  | .lit lex _ => some lex
  | .bnode _ => none

/-- The extension definitions of the set (objects of `sssom:extension_definitions`). -/
def readExtDefs (g : List Triple) (sn : Term) : List ExtDef :=
  (objectsOf g sn (sssomIri "extension_definitions")).map fun b =>
    { slotName := (objectsOf g b (sssomIri "slot_name")).head?.bind termValue,
      property := (objectsOf g b (sssomIri "property")).head?.bind termValue,
      typeHint := (objectsOf g b (sssomIri "type_hint")).head?.bind termValue }

/-- An extension value: a named resource for `linkml:Uriorcurie`, otherwise a literal read
according to its datatype (the type hint). -/
def extAtomOfTerm (hint : String) : Term → Option Atom
  | .iri v => if hint == "https://w3id.org/linkml/Uriorcurie" then some (.ref v) else none
  | .lit lex dt =>
    if dt == xsd "double" || dt == xsd "float" then
      some (((parseDouble (toL lex)).map Atom.num).getD (.str lex))
    else some (extAtom dt lex)
  | .bnode _ => none

/-- The extension values of a node, one per defined extension that has a value. -/
def readExt (g : List Triple) (ds : List ExtDef) (node : Term) : List (String × Atom) :=
  ds.filterMap fun d =>
    match d.slotName with
    | none => none
    | some n =>
      let p := d.property.getD (invalidPrefix ++ n)
      match objectsOf g node p with
      | t :: _ => (extAtomOfTerm (d.typeHint.getD xsdString) t).map (n, ·)
      | [] => none

/-- RDF, "Reading": the reader of `fromRdf` extended with `xsd:double` values, extension
definitions and extension values (on the set and on each mapping). -/
def fromRdfFull (o : RdfReadOpts) (g : List Triple) : Option MappingSet :=
  match findSet o g with
  | none => none
  | some (sn, id) =>
    let ds := readExtDefs g sn
    let info := readSlotsFull o g .mappingSet sn [.mapping_set_id, .curie_map]
    let ms := (objectsOf g sn (sssomIri "mappings")).map fun m =>
      let r := { readSlotsFull o g .mapping m [.record_id] with ext := readExt g ds m }
      match m with
      | .iri v => r.set .record_id [.ref v]
      | _ => r
    some { info := { info.set .mapping_set_id [.uri id] with ext := readExt g ds sn },
           extDefs := ds, mappings := ms }

/-- Reading an RDF document: the graph, and the prefix declarations as the CURIE map. -/
def fromRdfDoc (o : RdfReadOpts) (d : RdfDoc) : Option MappingSet :=
  (fromRdfFull o d.triples).map fun ms => { ms with curieMap := d.prefixes }

/-- The example graph of the page is read back with its confidences (`9.5E-1`, `1.0E0`) and
its extension values (`ext_fooable`). -/
example :
    (fromRdfFull {} rdfExampleGraph).map (fun ms =>
      (ms.extDefs.map ExtDef.slotName, ms.mappings.map (fun r => r.str1 .subject_id),
       ms.mappings.map (fun r => (r.get .confidence, r.ext)) ==
         [([.num ⟨95, 2⟩], [("ext_fooable", .bool true)]), ([.num ⟨10, 1⟩], [("ext_fooable", .bool false)])])) =
    some ([some "ext_fooable"], [some "https://kewl-foodie.inc/food/F001", some "https://kewl-foodie.inc/food/F002"],
      true) := by
  decide +kernel

/-- Written and read back: the confidences of the TSV example survive the round trip through
SSSOM/RDF (as numbers), and so do the extension values. -/
example :
    (readTsvL refYaml {} rdfExampleTsv).bind (fun ms => (fromRdfFull {} (toRdf ms)).map fun ms' =>
      (ms.mappings.zip ms'.mappings).all fun (a, b) =>
        (match a.get .confidence, b.get .confidence with
         | [.num x], [.num y] => x.eqv y
         | _, _ => false) && a.ext == b.ext) = some true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Sssom
