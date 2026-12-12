import Owl2Verify.SemWeb.Full.Sssom.TsvRead
/-!
  Owl2Verify.SemWeb.Full.Sssom.Rdf

  "The SSSOM/RDF serialisation format" (spec-formats-rdf) and "The JSON serialisation format"
  (spec-formats-json, "currently unspecified"):

  * an RDF graph model (IRIs, blank nodes, typed literals; triples as data);
  * the representation of slots: predicate (`slot_uri` or `sssom:` + name), values by type
    (entity reference and `NonRelativeURI` as IRIs, `date` as `xsd:date`, `double` as
    `xsd:double`, enumerations as the `meaning` IRI when there is one, else `xsd:string`),
    one triple per value of a multi-valued slot, extension slots by their property and type
    hint;
  * the representation of objects: `Mapping` (`owl:Axiom`, `record_id` or a blank node),
    `MappingSet` (`sssom:MappingSet`, named by `mapping_set_id`, no `curie_map` triples),
    `ExtensionDefinition` (blank node);
  * optional "direct triples" and the cases where they SHOULD NOT be injected;
  * a reader (`fromRdf`) with the pre-standard alternatives a reader MAY accept, which never
    looks at direct triples.

  Choices (Observations): string-typed slots (and `ncname`) are written as `xsd:string`
  literals, the case the text does not cover; `double` values use the canonical `xsd:double`
  lexical form (as the example shows, e.g. `9.5E-1`); blank nodes are numbered.
-/

namespace Owl2Verify.SemWeb.Full.Sssom

/-! ## RDF terms and graphs -/

/-- An RDF term. -/
inductive Term
  | iri (s : String)
  | bnode (n : Nat)
  | lit (lex : String) (dt : String)
  deriving DecidableEq, Repr

/-- A triple. -/
abbrev Triple := Term × Term × Term

/-- Graph equality as sets of triples. -/
def sameGraph (a b : List Triple) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

def xsd (n : String) : String := "http://www.w3.org/2001/XMLSchema#" ++ n
def rdfType : Term := .iri "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
def sssomIri (n : String) : String := "https://w3id.org/sssom/" ++ n

/-- Expand a CURIE of the schema (`slot_uri`, `meaning`). -/
def schemaIri (c : String) : String := (expandCurie schemaPrefixes c).getD c

/-- "the property indicated by the URI field in the LinkML description of the slot, if such a
field is present; or a property constructed by concatenating the https://w3id.org/sssom/
namespace and the name of the slot". -/
def slotPredicate (s : Slot) : String :=
  match s.slotUri with
  | some u => schemaIri u
  | none => sssomIri s.name

/-! ## Values -/

/-- Canonical `xsd:double` lexical form of a decimal (`9.5E-1`, `1.0E0`). -/
def doubleLex (d : Dec) : String :=
  let d' := stripZeros d
  let a := d'.mant.natAbs
  if a = 0 then "0.0E0" else
  let ds := natDigits a
  let e : Int := (ds.length : Int) - 1 - d'.exp
  let frac := match ds.tail with | [] => ['0'] | t => t
  let sign : List Char := if d'.mant < 0 then ['-'] else []
  String.ofList (sign ++ ds.take 1 ++ '.' :: frac ++ 'E' ::
    (if e < 0 then '-' :: natDigits e.natAbs else natDigits e.natAbs))

example : doubleLex ⟨95, 2⟩ = "9.5E-1" ∧ doubleLex ⟨1, 0⟩ = "1.0E0" := by decide +kernel

/-- The object of the triple for one value of slot `s`. -/
def valueTerm (cm : PrefixMap) (s : Slot) : Atom → Term
  | .ref v => .iri (expandRef' cm v)
  | .uri v => .iri v
  | .date d => .lit d.iso (xsd "date")
  | .num d => .lit (doubleLex d) (xsd "double")
  | .enum v =>
    match s.range with
    | .enum e => match e.meaningOf v with
      | some m => .iri (schemaIri m)
      | none => .lit v (xsd "string")
    | _ => .lit v (xsd "string")
  | .str v => .lit v (xsd "string")
  | .bool b => .lit (if b then "true" else "false") (xsd "boolean")
  | .int i => .lit (atomText (.int i)) (xsd "integer")
  | .dateTime v => .lit v (xsd "dateTime")
where
  expandRef' (cm : PrefixMap) (v : String) : String := (expandCurie (effectivePrefixes cm) v).getD v

/-- An extension value: "as a named RDF resource, if the type_hint of the extension definition
is linkml:Uriorcurie; otherwise, as a literal of the type indicated by the type_hint". -/
def extValueTerm (cm : PrefixMap) (hint : String) (a : Atom) : Term :=
  if hint == "https://w3id.org/linkml/Uriorcurie" then
    match a with
    | .ref v | .str v => .iri ((expandCurie (effectivePrefixes cm) v).getD v)
    | _ => .iri (atomText a)
  else .lit (atomText a) hint

/-- Triples of the slots of a record (all values; multi-valued slots give one triple per
value), except the slots in `skip`. -/
def slotTriples (cm : PrefixMap) (ds : List ExtDef) (node : Term) (skip : List Slot) (r : Rec) :
    List Triple :=
  (r.slots.filter fun e => !skip.contains e.1).flatMap (fun (s, vs) =>
    vs.map fun a => (node, Term.iri (slotPredicate s), valueTerm cm s a)) ++
  r.ext.map fun (k, a) =>
    let d := defFor ds k
    (node, Term.iri (extProperty cm d), extValueTerm cm (extTypeHint cm d) a)

/-! ## Objects -/

/-- The node of a mapping: its `record_id` (expanded), else a blank node. -/
def mappingNode (cm : PrefixMap) (i : Nat) (r : Rec) : Term :=
  match r.str1 .record_id with
  | some v => .iri ((expandCurie (effectivePrefixes cm) v).getD v)
  | none => .bnode i

/-- The node of the set: "a named RDF resource corresponding to the value of the
mapping_set_id slot". -/
def setNode (ms : MappingSet) : Term := .iri ((ms.info.str1 .mapping_set_id).getD "")

/-- Triples of an extension definition (a blank node of type `sssom:ExtensionDefinition`). -/
def extDefTriples (cm : PrefixMap) (b : Term) (d : ExtDef) : List Triple :=
  (b, rdfType, Term.iri (sssomIri "ExtensionDefinition")) ::
  (d.slotName.toList.map fun n => (b, Term.iri (sssomIri "slot_name"), Term.lit n (xsd "string"))) ++
  (d.property.toList.map fun p => (b, Term.iri (sssomIri "property"),
      Term.iri ((expandCurie (effectivePrefixes cm) p).getD p))) ++
  (d.typeHint.toList.map fun t => (b, Term.iri (sssomIri "type_hint"),
      Term.iri ((expandCurie (effectivePrefixes cm) t).getD t)))

/-- The SSSOM/RDF graph of a set. Blank nodes: mapping `i` is `_:i`, extension definition `j`
is `_:(n + j)` for `n` mappings. -/
def toRdf (ms : MappingSet) : List Triple :=
  let cm := ms.curieMap
  let n := ms.mappings.length
  let sn := setNode ms
  (sn, rdfType, Term.iri (sssomIri "MappingSet")) ::
  slotTriples cm ms.extDefs sn [.mapping_set_id, .curie_map] ms.info ++
  (ms.extDefs.zipIdx.flatMap fun (d, j) =>
    (sn, Term.iri (sssomIri "extension_definitions"), Term.bnode (n + j)) ::
    extDefTriples cm (.bnode (n + j)) d) ++
  (ms.mappings.zipIdx.flatMap fun (r, i) =>
    let m := mappingNode cm i r
    (sn, Term.iri (sssomIri "mappings"), m) :: (m, rdfType, Term.iri "http://www.w3.org/2002/07/owl#Axiom") ::
    slotTriples cm ms.extDefs m [.record_id] r)

/-- Multi-valued slots are never represented with `rdfs:Container` / `rdf:List` structures:
every value is the object of its own triple whose predicate is the slot's property. -/
theorem multivalued_one_triple_each (cm : PrefixMap) (ds : List ExtDef) (node : Term) (r : Rec)
    (s : Slot) (h : s ∈ r.slots.map Prod.fst) (hs : ([] : List Slot).contains s = false) :
    ∀ a ∈ r.get s, (node, Term.iri (slotPredicate s), valueTerm cm s a) ∈ slotTriples cm ds node [] r := by
  intro a ha
  simp only [slotTriples, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
  left
  simp only [Rec.get] at ha
  cases hf : r.slots.find? (fun e => e.1 == s) with
  | none => simp [hf] at ha
  | some e =>
    rw [hf] at ha
    have he := List.mem_of_find?_eq_some hf
    have hes : e.1 = s := by simpa using List.find?_some hf
    exact ⟨e, ⟨he, by simp⟩, a, ha, by rw [hes]⟩

/-! ## Direct triples -/

/-- "For every single mapping record in a set, implementations MAY additionally inject a single
triple of the form ?subject_id ?predicate_id ?object_id" — "SHOULD NOT" for literal mappings,
negated mappings, and records with `sssom:NoTermFound`. -/
def directTripleAllowed (cm : PrefixMap) (r : Rec) : Bool :=
  typeOf r .subject_type != some .rdfsLiteral && typeOf r .object_type != some .rdfsLiteral &&
  (r.str1 .predicate_modifier).isNone && !subjNTF cm r && !objNTF cm r

/-- The optional direct triples. -/
def directTriples (ms : MappingSet) : List Triple :=
  ms.mappings.filterMap fun r =>
    if directTripleAllowed ms.curieMap r then
      match r.str1 .subject_id, r.str1 .predicate_id, r.str1 .object_id with
      | some s, some p, some o =>
        let e (v : String) := Term.iri ((expandCurie (effectivePrefixes ms.curieMap) v).getD v)
        some (e s, e p, e o)
      | _, _, _ => none
    else none

/-! ## Reading -/

/-- Reader options: the alternatives of "Compatibility with pre-standard RDF representations"
that an implementation MAY accept when deserialising (never when serialising). -/
structure RdfReadOpts where
  anyUriLiteral : Bool := false
  stringEnums : Bool := false
  blankSet : Bool := false

/-- Objects of `(subj, pred, ?)`. -/
def objectsOf (g : List Triple) (subj : Term) (pred : String) : List Term :=
  g.filterMap fun (s, p, o) => if s == subj && p == Term.iri pred then some o else none

/-- Read one value of slot `s` from a term. -/
def atomOfTerm (o : RdfReadOpts) (s : Slot) : Term → Option Atom
  | .iri v =>
    match s.range with
    | .entityReference | .uriorcurie => some (.ref v)
    | .nonRelativeURI | .uri => some (.uri v)
    | .enum e => (e.values.find? fun x => (e.meaningOf x).map schemaIri == some v).map Atom.enum
    | _ => none
  | .lit lex dt =>
    match s.range with
    | .string | .ncname => if dt == xsd "string" then some (.str lex) else none
    | .date => if dt == xsd "date" then (parseDate (toL lex)).map Atom.date else none
    | .double => none -- the xsd:double lexical space is not parsed back (see the coverage file)
    | .nonRelativeURI | .uri => if o.anyUriLiteral && dt == xsd "anyURI" then some (.uri lex) else none
    | .enum e =>
      if dt == xsd "string" && e.values.contains lex &&
         ((e.meaningOf lex).isNone || o.stringEnums) then some (.enum lex) else none
    | _ => none
  | .bnode _ => none

/-- Read the standard slots of a class from a node (doubles are left to a lexical-form parser
that is not modelled: `xsd:double` values are not read back). -/
def readSlots (o : RdfReadOpts) (g : List Triple) (c : Cls) (node : Term) (skip : List Slot) : Rec :=
  { slots := (c.slots.filter fun s => !skip.contains s && !(match s.range with | .cls _ => true | _ => false)).filterMap
      fun s => match (objectsOf g node (slotPredicate s)).filterMap (atomOfTerm o s) with
        | [] => none
        | vs => some (s, vs) }

/-- The set node: the subject of `rdf:type sssom:MappingSet`; with `blankSet`, a blank node
whose `sssom:mapping_set_id` gives the identifier. -/
def findSet (o : RdfReadOpts) (g : List Triple) : Option (Term × String) :=
  match g.find? (fun (_, p, ob) => p == rdfType && ob == Term.iri (sssomIri "MappingSet")) with
  | some (.iri v, _, _) => some (.iri v, v)
  | some (.bnode b, _, _) =>
    if o.blankSet then
      match objectsOf g (.bnode b) (sssomIri "mapping_set_id") with
      | Term.iri v :: _ => some (.bnode b, v)
      | Term.lit v dt :: _ => if o.anyUriLiteral && dt == xsd "anyURI" then some (.bnode b, v) else none
      | _ => none
    else none
  | _ => none

/-- Reader: the set's slots, and one record per object of `sssom:mappings` ("a SSSOM/RDF reader
MUST NOT expect the presence of such [direct] triples, and if they are present MUST NOT use them
to construct mapping records": records are built from the mapping nodes only). Extension slots
are not read back (choice). -/
def fromRdf (o : RdfReadOpts) (g : List Triple) : Option MappingSet :=
  match findSet o g with
  | none => none
  | some (sn, id) =>
    let info := readSlots o g .mappingSet sn [.mapping_set_id, .curie_map]
    let ms := (objectsOf g sn (sssomIri "mappings")).map fun m =>
      let r := readSlots o g .mapping m [.record_id]
      match m with
      | .iri v => r.set .record_id [.ref v]
      | _ => r
    some { info := info.set .mapping_set_id [.uri id], mappings := ms }

/-! ## The example of the SSSOM/RDF page -/

/-- The SSSOM/TSV set of the RDF example. -/
def rdfExampleTsv : List Char :=
  chars! "#curie_map:\n#  EXT: https://example.org/properties/\n#  FOODON: http://purl.obolibrary.org/obo/FOODON_\n#  KF_FOOD: https://kewl-foodie.inc/food/\n#  ORCID: https://orcid.org/\n#mapping_set_id: https://example.org/sample-set\n#mapping_set_description: Manually curated alignment of KEWL FOODIE INC internal food and nutrition database with Food Ontology (FOODON). Intended to be used for ontological analysis and grouping of KEWL FOODIE INC related data.\n#license: https://creativecommons.org/licenses/by/4.0/\n#mapping_date: 2025-07-14\n#extension_definitions:\n#  - slot_name: ext_fooable\n#    property: EXT:isFooable\n#    type_hint: xsd:boolean\nsubject_id\tsubject_label\tpredicate_id\tobject_id\tobject_label\tmapping_justification\tauthor_id\tconfidence\text_fooable\nKF_FOOD:F001\tapple\tskos:exactMatch\tFOODON:00002473\tapple (whole)\tsemapv:ManualMappingCuration\tORCID:0000-0002-7356-1779\t0.95\ttrue\nKF_FOOD:F002\tgala\tskos:exactMatch\tFOODON:00003348\tGala apple (whole)\tsemapv:ManualMappingCuration\tORCID:0000-0002-7356-1779\t1\tfalse\n"

private def I (s : String) : Term := .iri s
private def S (s : String) : Term := .lit s (xsd "string")
private def setI : Term := I "https://example.org/sample-set"
private def descr : String := "Manually curated alignment of KEWL FOODIE INC internal food and nutrition database with Food Ontology (FOODON). Intended to be used for ontological analysis and grouping of KEWL FOODIE INC related data."

private def mapTriples (b : Nat) (subj obj sl ol conf : String) (foo : Bool) : List Triple :=
  [(setI, I (sssomIri "mappings"), .bnode b),
   (.bnode b, rdfType, I "http://www.w3.org/2002/07/owl#Axiom"),
   (.bnode b, I "http://purl.org/pav/authoredBy", I "https://orcid.org/0000-0002-7356-1779"),
   (.bnode b, I "http://purl.org/dc/terms/created", .lit "2025-07-14" (xsd "date")),
   (.bnode b, I "http://www.w3.org/2002/07/owl#annotatedProperty", I "http://www.w3.org/2004/02/skos/core#exactMatch"),
   (.bnode b, I "http://www.w3.org/2002/07/owl#annotatedSource", I subj),
   (.bnode b, I "http://www.w3.org/2002/07/owl#annotatedTarget", I obj),
   (.bnode b, I "https://example.org/properties/isFooable", .lit (if foo then "true" else "false") (xsd "boolean")),
   (.bnode b, I (sssomIri "confidence"), .lit conf (xsd "double")),
   (.bnode b, I (sssomIri "mapping_justification"), I "https://w3id.org/semapv/vocab/ManualMappingCuration"),
   (.bnode b, I (sssomIri "object_label"), S ol),
   (.bnode b, I (sssomIri "subject_label"), S sl)]

/-- The Turtle example of the page, as triples (blank nodes numbered: the two mappings `_:0`,
`_:1`, the extension definition `_:2`). -/
def rdfExampleGraph : List Triple :=
  [(setI, rdfType, I (sssomIri "MappingSet")),
   (setI, I "http://purl.org/dc/terms/description", S descr),
   (setI, I "http://purl.org/dc/terms/license", I "https://creativecommons.org/licenses/by/4.0/"),
   (setI, I (sssomIri "extension_definitions"), .bnode 2),
   (.bnode 2, I (sssomIri "property"), I "https://example.org/properties/isFooable"),
   (.bnode 2, I (sssomIri "slot_name"), S "ext_fooable"),
   (.bnode 2, I (sssomIri "type_hint"), I (xsd "boolean"))] ++
  mapTriples 0 "https://kewl-foodie.inc/food/F001" "http://purl.obolibrary.org/obo/FOODON_00002473"
    "apple" "apple (whole)" "9.5E-1" true ++
  mapTriples 1 "https://kewl-foodie.inc/food/F002" "http://purl.obolibrary.org/obo/FOODON_00003348"
    "gala" "Gala apple (whole)" "1.0E0" false

/-- The writer, applied to the set read (and propagated) from the TSV form, gives the example's
triples plus one: the `rdf:type sssom:ExtensionDefinition` triple that "The RDF type of an
ExtensionDefinition object is sssom:ExtensionDefinition" requires and the example omits. -/
theorem rdf_example :
    (readTsvL refYaml {} rdfExampleTsv).map (fun ms => sameGraph (toRdf ms)
      ((.bnode 2, rdfType, I (sssomIri "ExtensionDefinition")) :: rdfExampleGraph)) = some true := by
  decide +kernel

/-- The reader recovers the identifiers and labels of the two mappings from the example graph. -/
theorem rdf_example_read :
    (fromRdf {} rdfExampleGraph).map (fun ms => ms.mappings.map fun r =>
      (r.str1 .subject_id, r.str1 .subject_label)) =
    some [(some "https://kewl-foodie.inc/food/F001", some "apple"),
          (some "https://kewl-foodie.inc/food/F002", some "gala")] := by decide +kernel

/-- Direct triples added to the example graph change nothing that the reader builds. -/
theorem rdf_reader_ignores_direct :
    fromRdf {} (rdfExampleGraph ++
      [(I "https://kewl-foodie.inc/food/F001", I "http://www.w3.org/2004/02/skos/core#exactMatch",
        I "http://purl.obolibrary.org/obo/FOODON_00002473")]) = fromRdf {} rdfExampleGraph := by
  decide +kernel

/-- Enumeration values: "A subject_type slot with the value owl class is represented by
?object sssom:subject_type <http://www.w3.org/2002/07/owl#Class>", while "a mapping_cardinality
slot with the value 1:1 is represented by ?object sssom:mapping_cardinality "1:1"^^xsd:string". -/
example : valueTerm [] .subject_type (.enum "owl class") = .iri "http://www.w3.org/2002/07/owl#Class" ∧
    valueTerm [] .mapping_cardinality (.enum "1:1") = .lit "1:1" (xsd "string") ∧
    slotPredicate .subject_type = sssomIri "subject_type" := by decide +kernel

/-- Pre-standard alternatives: `"https://www.ohdsi.org/"^^xsd:anyURI` for `mapping_provider` and
`"Not"^^xsd:string` for `predicate_modifier` are read only with the corresponding option. -/
example : atomOfTerm {} .mapping_provider (.lit "https://www.ohdsi.org/" (xsd "anyURI")) = none ∧
    atomOfTerm { anyUriLiteral := true } .mapping_provider (.lit "https://www.ohdsi.org/" (xsd "anyURI")) =
      some (.uri "https://www.ohdsi.org/") ∧
    atomOfTerm {} .predicate_modifier (.lit "Not" (xsd "string")) = none ∧
    atomOfTerm { stringEnums := true } .predicate_modifier (.lit "Not" (xsd "string")) = some (.enum "Not") ∧
    atomOfTerm {} .predicate_modifier (.iri (sssomIri "NegatedPredicate")) = some (.enum "Not") := by
  decide +kernel

/-- The blank-node set of the compatibility section is found only with `blankSet`. -/
example :
    let g : List Triple := [(.bnode 0, rdfType, I (sssomIri "MappingSet")),
      (.bnode 0, I (sssomIri "mapping_set_id"), I "https://example.org/myset")]
    (findSet {} g).isNone = true ∧ findSet { blankSet := true } g = some (.bnode 0, "https://example.org/myset") := by
  decide +kernel

/-- The specification's own examples of value typing ("e.g." lists) agree with the schema's
ranges. -/
theorem rdf_value_type_examples :
    [Slot.subject_id, .mapping_justification, .subject_source].all (·.range == .entityReference) ∧
    [Slot.license, .mapping_provider, .issue_tracker].all (·.range == .nonRelativeURI) ∧
    [Slot.mapping_date, .publication_date].all (·.range == .date) ∧
    [Slot.mapping_set_confidence, .confidence, .similarity_score].all (·.range == .double) ∧
    [Slot.sssom_version, .mapping_cardinality, .subject_type].all
      (fun s => match s.range with | .enum _ => true | _ => false) ∧
    [Slot.creator_id, .see_also, .object_match_field].all Slot.multivalued = true := by decide

/-- Within each class, distinct slots have distinct RDF predicates (so that the reader can
recover every slot). -/
theorem predicates_injective :
    (mappingSlots.map slotPredicate).Nodup ∧ (mappingSetSlots.map slotPredicate).Nodup := by
  decide +kernel

/-! ## SSSOM/JSON -/

/-- "The JSON serialisation format is currently unspecified." Only the intended shape can be
stated: a JSON value (RFC 8259) serialising the `MappingSet` "more-or-less directly". -/
inductive Json
  | null | bool (b : Bool) | num (d : Dec) | str (s : String)
  | arr (xs : List Json) | obj (kvs : List (String × Json))

end Owl2Verify.SemWeb.Full.Sssom
