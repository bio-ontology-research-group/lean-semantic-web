import Owl2Verify.SemWeb.Full.OboFormat.Owl

/-!
# OBO Flat File Format 1.4: the translation T to OWL 2 (§5)

The translation function T of §5 on a processed document (`process`, §4): ontology IRI (§5.0.2),
headers (§5.0.3), `owl-axioms` (§5.0.4), declarations (§5.1), Term frames (§5.2), class
expressions (§5.3), Typedef frames (§5.4, with the inferred axioms), Instance frames (§5.5),
common elements (§5.6), qualifiers (§5.7), vocabulary (§5.8), identifiers (§5.9) and the
post-processing of §5.10.

Choices where the tables leave something open are marked in the doc comments and listed as
Observations in the coverage file.  Two readings: `printed` takes every table cell as printed
wherever that has a meaning; `repaired` applies the repairs of Observations 19-24.
-/

namespace Owl2Verify.SemWeb.Full.OboFormat

open Gram (LexParams defaultLex)

/-- Parameters of the translation for what §5 does not define. -/
structure TParams where
  rd : Reading
  /-- `T^OntID(Header[@ontology], Header[@data-version])`: the version IRI is not defined in
  §5.0.2 (only the ontology IRI is); arguments: ontology value, data-version value. -/
  versionIRI : Text → Text → Option IRI
  /-- §5.0.4: the OWL functional-syntax reading of the concatenated `owl-axioms` text, with the
  pre-declared prefixes (OWL 2 Structural Specification, another specification). -/
  fss : List (Text × Text) → Text → Option (List Axiom)

/-- Default parameters: no version IRI, `owl-axioms` text kept as one raw axiom. -/
def defaultTP (rd : Reading) : TParams where
  rd := rd
  versionIRI := fun _ _ => none
  fss := fun _ t => some [.raw t]

/-! ## §5.0.2 Ontology IRIs -/

/-- §5.0.2 "An ontology is in abbreviated form if it contains only alphanumeric characters, plus
'_', '-' and '.'". -/
def isAbbreviatedOnt (v : Text) : Bool :=
  v.all fun c => isAlphaChar c || isDigit c || c == cUnderscore || c == 45 || c == 46

/-- §5.0.2 `T^OntID(IRI) = IRI`; `T^OntID(abbreviated-ID) = 'http://purl.obolibrary.org/obo/'
abbreviated-ID '.owl'`. -/
def tOntID (v : Text) : IRI := if isAbbreviatedOnt v then oboNS ++ v ++ obo! ".owl" else v

/-! ## §5.9 Identifiers -/

/-- The translation context: reading, ontology IRI, ID spaces of the header, the relation
substitutions of §5.9.3, and the frames (for `TypedefFrames[Rel-ID]`). -/
structure Ctx where
  rd : Reading
  ont : IRI
  idspaces : List (Text × Text)
  relMap : List (Text × Text)
  frames : List Frame

/-- §5.9 "Mapping ID Prefixes": "If the OBODoc header tag contains an idspace clause
idspace(IDPrefix URIPrefix), then the value of T^prefix(IDPrefix) is URIPrefix"; otherwise
"'http://purl.obolibrary.org/obo/prefix_'". -/
def tPrefix (c : Ctx) (p : Text) : Text :=
  match lookup p c.idspaces with
  | some u => u
  | none => oboNS ++ p ++ [cUnderscore]

/-- §5.9.2 table "Translation of identifiers" (with `URL-as-ID` recognised first). -/
def tIdBase (c : Ctx) (raw : Text) : IRI :=
  match classifyId raw with
  | .canonical p l => tPrefix c p ++ l
  | .nonCanonical p l => tPrefix c p ++ [cHash] ++ l
  | .unprefixed t => c.ont ++ [cHash] ++ t
  | .url t => t

/-- T on an identifier: §5.9.3 relation substitution, then §5.9.2. -/
def tId (c : Ctx) (raw : Text) : IRI :=
  match lookup raw c.relMap with
  | some formal => tIdBase c formal
  | none => tIdBase c raw

/-- T on a name that may be a vocabulary item of §5.8 (tags, qualifier names, relation IDs):
the hard-coded table first, then §5.9.  In the repaired reading the tag `def` is the table's
`definition` (Observation 21). -/
def tName (c : Ctx) (n : Text) : IRI :=
  let n' := if c.rd == .repaired && n == obo! "def" then obo! "definition" else n
  match lookup n' vocabularyTable with
  | some i => i
  | none => tId c n

/-- The ID spaces declared in a header (`idspace(IDPrefix URIPrefix)`). -/
def headerIdspaces (d : Doc) : List (Text × Text) :=
  (d.headerWithTag (obo! "idspace")).filterMap fun cl =>
    match cl.vals with
    | .id p :: .str u :: _ => some (unescape p, u)
    | _ => none

/-- The xref identifiers of a frame. -/
def frameXrefs (f : Frame) : List Text :=
  dedup <| (f.withTag (obo! "xref")).flatMap fun cl =>
    cl.vals.flatMap fun v => match v with | .xrefs xs => xs.map (·.id) | _ => []

/-- §5.9.3 "Special Rules for Relations": the formal identifier for an unprefixed Typedef id.
`none` inside `some`: no substitution.  Outer `none`: "If these rules produce no clear winner,
the source document is invalid." -/
def relFormal (spaces : List (Text × Text)) (f : Frame) : Option (Option Text) :=
  match f.kind, classifyId f.id with
  | .typedef, .unprefixed _ =>
    let xs := frameXrefs f
    match xs with
    | [] => some none
    | [x] => some (some x)
    | _ =>
      let tier1 := xs.filter fun x => idPrefix? x == some (obo! "BFO") || idPrefix? x == some (obo! "RO")
      match tier1 with
      | [x] => some (some x)
      | _ :: _ :: _ => none
      | [] =>
        let tier2 := xs.filter fun x => match idPrefix? x with
          | some p => (lookup p spaces).isSome
          | none => false
        match tier2 with
        | [x] => some (some x)
        | _ => none
  | _, _ => some none

/-- All relation substitutions of a document, or `none` if one Typedef has no clear winner. -/
def relMapOf (spaces : List (Text × Text)) : List Frame → Option (List (Text × Text))
  | [] => some []
  | f :: fs =>
    (relFormal spaces f).bind fun r => (relMapOf spaces fs).map fun m =>
      match r with
      | some x => (f.id, x) :: m
      | none => m

/-- §5.9.3 "A side effect of this substitution is the generation of an annotation assertion that
preserves the original shorthand relation: AnnotationAssertion(T(shorthand) T(Formal-ID)
"Original-ID"^^xsd:string)". -/
def shorthandAxioms (c : Ctx) : List Axiom :=
  c.relMap.map fun (orig, formal) =>
    .annAssertion [] (tName c (obo! "shorthand")) (tIdBase c formal) (strLit (unescape orig))

/-! ## §5.7 Qualifiers -/

/-- §5.7 "The following qualifiers are not translated to annotations: cardinality,
minCardinality, maxCardinality, gci_relation, gci_filler". -/
def untranslatedQualifiers : List Text :=
  [obo! "cardinality", obo! "minCardinality", obo! "maxCardinality", obo! "gci_relation", obo! "gci_filler"]

/-- §5.7 `Qualifier1 ... QualifierN ↦ T(Qualifier1) ... T(QualifierN)`,
`Qualifier(Name,Value) ↦ Annotation( T(Name) T(Value))`. -/
def tQuals (c : Ctx) (qs : List Qualifier) : List Ann :=
  (qs.filter fun q => !untranslatedQualifiers.contains q.name).map fun q =>
    ⟨tName c q.name, strLit q.value⟩

/-- §5.7 `ann(Xref1...XrefN Qualifiers) ↦ Annotation( T(xref) T(Xref1)) .. Annotation( T(xref)
T(XrefN)) T(Qualifiers)` (the table prints `Xref1` twice; Observation 22).  T of an xref is T of
its identifier (§5.9); its description is not translated. -/
def tAnnXrefs (c : Ctx) (xs : List Xref) (qs : List Qualifier) : List Ann :=
  xs.map (fun x => ⟨tName c (obo! "xref"), .iri (tId c x.id)⟩) ++ tQuals c qs

/-! ## §5.3 Class expressions -/

/-- The numeric value of a cardinality qualifier (absent if not a decimal numeral). -/
def numQ (qs : List Qualifier) (n : Text) : Option Nat := (qualVal qs n).bind natOfDigits?

/-- Is `t(true)` in `TypedefFrames[R]`? -/
def typedefTrue (c : Ctx) (r t : Text) : Bool :=
  match typedefOf c.frames r with
  | some f => f.hasTrue t
  | none => false

/-- §5.3 table "Translation of class expressions to OWL": `rel(Rel-ID Class-ID Qualifiers)`.
"Mappings are listed in order of precedence ... only the first match counts."  The sixth row's
`ObjectIntersectionOf( ObjectSomeValuesFrom(X T(Rel-ID) T(Class-ID) ObjectAllValuesFrom(X ...)`
is read without the stray `X` (Observation 23). -/
def tRel (c : Ctx) (r x : Text) (qs : List Qualifier) : CE :=
  let p := tId c r
  let cx := CE.cls (tId c x)
  match numQ qs (obo! "cardinality") with
  | some n => .exact n p cx
  | none =>
    if numQ qs (obo! "maxCardinality") == some 0 then .all p (.not cx)
    else match numQ qs (obo! "minCardinality"), numQ qs (obo! "maxCardinality") with
      | some a, some b => .and [.min a p cx, .max b p cx]
      | some a, none => .min a p cx
      | none, some b => .max b p cx
      | none, none =>
        if qualVal qs (obo! "all_only") == some (obo! "true") then
          if qualVal qs (obo! "all_some") == some (obo! "true") then .and [.some p cx, .all p cx]
          else .all p cx
        else if typedefTrue c r (obo! "is_class_level") then .hasValue p (tId c x)
        else .some p cx

/-- §5.2.2 "If Qualifiers contains the tags gci_relation and gci_filler then T(Class-ID) in 5.2.1
is translated as a class expression: ObjectIntersectionOf(T(Class-ID)
ObjectSomeValuesFrom(T(GCI-Relation) T(GCI-Filler)))". -/
def tSubject (c : Ctx) (i : Text) (qs : List Qualifier) : CE :=
  match qualVal qs (obo! "gci_relation"), qualVal qs (obo! "gci_filler") with
  | some r, some f => .and [.cls (tId c i), .some (tId c r) (.cls (tId c f))]
  | _, _ => .cls (tId c i)

/-! ## §5.2 Term frames -/

/-- Is `Rel-ID` a metadata tag (`is_metadata_tag(true) ∈ TypedefFrames[Rel-ID]`)? -/
def isMetadata (c : Ctx) (r : Text) : Bool := typedefTrue c r (obo! "is_metadata_tag")

/-- §5.2.1 table "Translation of Term frames to OWL", rows for one clause (`is_a`,
`relationship`, `disjoint_from`, `equivalent_to`).  The metadata `relationship` row is printed
`AnnotationAssertion(T(Qualifiers) T(Class-ID) T(Rel-ID) T(Target-Class-ID))`, with the class in
the property position; it is read with `T(Rel-ID)` as the property (Observation 20). -/
def tTermClause (c : Ctx) (i : Text) (cl : Clause) : List Axiom :=
  let ann := tQuals c cl.quals
  let subj := tSubject c i cl.quals
  match cl.vals with
  | [.id x] =>
    if cl.tag == obo! "is_a" then [.subClassOf ann subj (.cls (tId c x))]
    else if cl.tag == obo! "disjoint_from" then [.disjointClasses ann [subj, .cls (tId c x)]]
    else if cl.tag == obo! "equivalent_to" then [.equivClasses ann [subj, .cls (tId c x)]]
    else []
  | [.id r, .id x] =>
    if cl.tag == obo! "relationship" then
      if isMetadata c r then [.annAssertion ann (tId c r) (tId c i) (.iri (tId c x))]
      else [.subClassOf ann subj (tRel c r x cl.quals)]
    else []
  | _ => []

/-- §5.2.1 the `intersection_of` and `union_of` rows: all such clauses of the frame together.
"EquivalentClasses(T(Qualifiers1 .. QualifiersN+M) T(Class-ID) ObjectIntersectionOf( T(GenusClass1)
... T(rel(Rel-ID1 TargetClass-ID1 Qualifiers)) ...))". -/
def tTermSets (c : Ctx) (f : Frame) : List Axiom :=
  let ints := f.withTag (obo! "intersection_of")
  let uns := f.withTag (obo! "union_of")
  let qsI := ints.flatMap (·.quals)
  let qsU := uns.flatMap (·.quals)
  let genus := ints.filterMap fun cl => match cl.vals with | [.id x] => some (CE.cls (tId c x)) | _ => none
  let diff := ints.filterMap fun cl => match cl.vals with
    | [.id r, .id x] => some (tRel c r x cl.quals) | _ => none
  let ops := uns.filterMap fun cl => match cl.vals with | [.id x] => some (CE.cls (tId c x)) | _ => none
  (if ints.isEmpty then [] else [.equivClasses (tQuals c qsI) [tSubject c f.id qsI, .and (genus ++ diff)]]) ++
  (if uns.isEmpty then [] else [.equivClasses (tQuals c qsU) [tSubject c f.id qsU, .or ops]])

/-! ## §5.4 Typedef frames -/

/-- The annotation property for the `union_of` row, printed `T(union_intersection_of)`. -/
def unionAnnName : Text := obo! "union_intersection_of"

/-- `"true"^^xsd:boolean`, the value `T(true)`. -/
def trueLit : AVal := .lit ⟨obo! "true", xsdBoolean⟩

/-- §5.4 table "Translation of Typedef frames to OWL", rows for one clause.  The
`equivalent_to_chain` row's second part `AnnotationAssertion( TODO )` has no content and is not
produced.  The `is_<characteristic>` rows exist only for the value `true`. -/
def tTypedefClause (c : Ctx) (i : Text) (cl : Clause) : List Axiom :=
  let ann := tQuals c cl.quals
  let rel := tId c i
  let t := cl.tag
  match cl.vals with
  | [.id x] =>
    let tx := tId c x
    if t == obo! "is_a" then [.subObjProp ann [rel] tx]
    else if t == obo! "domain" then [.domain ann rel (.cls tx)]
    else if t == obo! "range" then [.range ann rel (.cls tx)]
    else if t == obo! "disjoint_from" then [.disjointObjProps ann rel tx]
    else if t == obo! "inverse_of" then [.inverseProps ann rel tx]
    else if t == obo! "equivalent_to" then [.equivObjProps ann rel tx]
    else if t == obo! "intersection_of" then
      [.subObjProp ann [rel] tx, .annAssertion ann (tName c (obo! "relation_intersection_of")) rel (.iri tx)]
    else if t == obo! "union_of" then
      [.subObjProp ann [tx] rel, .annAssertion ann (tName c unionAnnName) rel (.iri tx)]
    else if t == obo! "transitive_over" then [.subObjProp ann [rel, tx] rel]
    else if t == obo! "disjoint_over" then [.annAssertion ann (tName c (obo! "disjoint_over")) rel (.iri tx)]
    else []
  | [.id x, .id y] =>
    if t == obo! "relationship" then [.annAssertion ann (tId c x) rel (.iri (tId c y))]
    else if t == obo! "holds_over_chain" || t == obo! "equivalent_to_chain" then
      [.subObjProp ann [tId c x, tId c y] rel]
    else []
  | [.bool true] =>
    if t == obo! "is_cyclic" then [.annAssertion ann (tName c (obo! "is_cyclic")) rel trueLit]
    else if t == obo! "is_transitive" then [.transitive ann rel]
    else if t == obo! "is_anti_symmetric" then [.annAssertion ann (tName c (obo! "is_anti_symmetric")) rel trueLit]
    else if t == obo! "is_reflexive" then [.reflexive ann rel]
    else if t == obo! "is_symmetric" then [.symmetric ann rel]
    else if t == obo! "is_asymmetric" then [.asymmetric ann rel]
    else if t == obo! "is_functional" then [.functional ann rel]
    else if t == obo! "is_inverse_functional" then [.invFunctional ann rel]
    else []
  | [.str s, .xrefs _] =>
    if t == obo! "expand_expression_to" || t == obo! "expand_assertion_to" then
      [.annAssertion ann (tName c t) rel (strLit s)]
    else []
  | _ => []

/-- §5.4 "Inferred Axioms": table "Additional axioms generated by equivalent_to_chain clauses".
The second row is printed `SubObjectPropertyOf(ObjectPropertyChain( T(Rel-ID) T(Rel1-ID) )
T(Rel-ID))`; the repaired reading has `ObjectPropertyChain( T(Rel1-ID) T(Rel-ID) )`
(Observation 24, see `SemanticsChecks`). -/
def tInferred (c : Ctx) (i : Text) (cl : Clause) : List Axiom :=
  let rel := tId c i
  match cl.tag == obo! "equivalent_to_chain", cl.vals with
  | true, [.id r1, .id r2] =>
    (if typedefTrue c r2 (obo! "is_transitive") then [.subObjProp [] [rel, tId c r2] rel] else []) ++
    (if typedefTrue c r1 (obo! "is_transitive") then
      match c.rd with
      | .printed => [.subObjProp [] [rel, tId c r1] rel]
      | .repaired => [.subObjProp [] [tId c r1, rel] rel]
    else [])
  | _, _ => []

/-! ## §5.5 Instance frames -/

/-- §5.5 table "Translation of Instance frames to OWL". -/
def tInstanceClause (c : Ctx) (i : Text) (cl : Clause) : List Axiom :=
  let ann := tQuals c cl.quals
  match cl.vals with
  | [.id x] =>
    if cl.tag == obo! "instance_of" then [.classAssertion ann (.cls (tId c x)) (tId c i)] else []
  | [.id r, .id x] =>
    if cl.tag == obo! "relationship" then [.objPropAssertion ann (tId c r) (tId c i) (tId c x)] else []
  | _ => []

/-! ## §5.6 Common elements -/

/-- `T^literal(Value XSD-Type)`: the datatype identifier is translated by §5.9 in the printed
reading (so `xsd:string` becomes `http://purl.obolibrary.org/obo/xsd_#string`); the repaired
reading expands the §5.0.4 pre-declared prefixes first (Observation 19). -/
def tDatatype (c : Ctx) (raw : Text) : IRI :=
  match c.rd, classifyId raw with
  | .repaired, .nonCanonical p l =>
    match lookup p predeclaredPrefixes with
    | some ns => ns ++ l
    | none => tId c raw
  | _, _ => tId c raw

/-- The synonym annotation property of a scope (§5.6 rows `synonym(String 'EXACT' ...)` etc.). -/
def scopeProp (sc : Text) : Text :=
  if sc == obo! "EXACT" then obo! "exactSynonym"
  else if sc == obo! "NARROW" then obo! "narrowSynonym"
  else if sc == obo! "BROAD" then obo! "broadSynonym"
  else obo! "relatedSynonym"

/-- The tags with their own row in §5.2-§5.6 for a frame type (the other single-valued clauses
fall under the generic row `<Tag>(String Qualifiers)`). -/
def specificTags : FrameKind → List Text
  | .term => [obo! "is_a", obo! "relationship", obo! "intersection_of", obo! "union_of",
      obo! "disjoint_from", obo! "equivalent_to"]
  | .typedef => [obo! "is_a", obo! "domain", obo! "range", obo! "disjoint_from", obo! "inverse_of",
      obo! "equivalent_to", obo! "relationship", obo! "intersection_of", obo! "union_of",
      obo! "transitive_over", obo! "holds_over_chain", obo! "equivalent_to_chain", obo! "disjoint_over",
      obo! "is_cyclic", obo! "is_transitive", obo! "is_anti_symmetric", obo! "is_reflexive",
      obo! "is_symmetric", obo! "is_asymmetric", obo! "is_functional", obo! "is_inverse_functional",
      obo! "expand_expression_to", obo! "expand_assertion_to"]
  | .instance => [obo! "instance_of", obo! "relationship"]

/-- §5.6 table "Translation of common frame elements", rows for one clause.  The generic last
row `<Tag>(String Qualifiers)` is applied to the other single-valued clauses whose value is a
string or an identifier, and to `is_obsolete` (which has an entry in §5.8); Boolean flags with a
meaning elsewhere (`is_anonymous`, `builtin`, `is_metadata_tag`, `is_class_level`) produce no
annotation (Observation 25). -/
def tCommonClause (c : Ctx) (k : FrameKind) (i : Text) (cl : Clause) : List Axiom :=
  let ann := tQuals c cl.quals
  let s := tId c i
  let t := cl.tag
  if t == obo! "name" then
    match cl.vals with | [.str v] => [.annAssertion ann (tName c t) s (strLit v)] | _ => []
  else if t == obo! "def" then
    match cl.vals with
    | [.str v, .xrefs xs] => [.annAssertion (tAnnXrefs c xs cl.quals) (tName c t) s (strLit v)]
    | _ => []
  else if t == obo! "synonym" then
    match cl.vals with
    | [.str v, .str sc, .xrefs xs] =>
      [.annAssertion (tAnnXrefs c xs cl.quals) (tName c (scopeProp sc)) s (strLit v)]
    | [.str v, .str sc, .id ty, .xrefs xs] =>
      -- §5.7 `ann( Type Xrefs Qualifiers) ↦ Annotation( T(synonym-type) T(Type)) T(Xrefs Qualifiers)`
      [.annAssertion (⟨tName c (obo! "synonym-type"), .iri (tId c ty)⟩ :: tAnnXrefs c xs cl.quals)
        (tName c (scopeProp sc)) s (strLit v)]
    | _ => []
  else if t == obo! "creation_date" then
    match cl.vals with | [.str v] => [.annAssertion ann (tName c t) s (strLit v)] | _ => []
  else if t == obo! "xref" then
    match cl.vals with
    | [.xrefs [x]] => [.annAssertion ann (tName c t) s (.iri (tId c x.id))]
    | _ => []
  else if t == obo! "property_value" then
    match cl.vals with
    | [.id r, .id e] => [.annAssertion ann (tId c r) s (.iri (tId c e))]
    | [.id r, .str v, .id dt] => [.annAssertion ann (tId c r) s (.lit ⟨v, tDatatype c dt⟩)]
    | _ => []
  else if t == obo! "subset" then
    match cl.vals with | [.id x] => [.annAssertion [] (tName c t) s (.iri (tId c x))] | _ => []
  else if (specificTags k).contains t then []
  else if t == obo! "namespace" then
    -- `OBONamespace` is not defined (Observation 5); §4.3 calls namespaces "semantics-free
    -- properties", so `T(String)` is the literal of its text
    match cl.vals with | [.id v] => [.annAssertion ann (tName c t) s (strLit (unescape v))] | _ => []
  else match cl.vals with
    | [.str v] => [.annAssertion ann (tName c t) s (strLit v)]
    | [.id v] => [.annAssertion ann (tName c t) s (.iri (tId c v))]
    | [.bool b] =>
      if t == obo! "is_obsolete" then
        [.annAssertion ann (tName c t) s (.lit ⟨if b then obo! "true" else obo! "false", xsdBoolean⟩)]
      else []
    | _ => []

/-! ## §5.1 Frames -/

/-- §5.1 table "Mapping of frames/stanzas to OWL": the declaration, then the frame-type rows,
then the common rows. -/
def tFrame (c : Ctx) (f : Frame) : List Axiom :=
  let i := tId c f.id
  match f.kind with
  | .term =>
    .declClass i :: (f.clauses.flatMap (tTermClause c f.id) ++ tTermSets c f ++
      f.clauses.flatMap (tCommonClause c .term f.id))
  | .typedef =>
    (if f.hasTrue (obo! "is_metadata_tag") then Axiom.declAnnProp i else .declObjProp i) ::
      (f.clauses.flatMap (tTypedefClause c f.id) ++ f.clauses.flatMap (tInferred c f.id) ++
        f.clauses.flatMap (tCommonClause c .typedef f.id))
  | .instance =>
    .declInd i :: (f.clauses.flatMap (tInstanceClause c f.id) ++
      f.clauses.flatMap (tCommonClause c .instance f.id))

/-! ## §5.0.3 Headers and §5.0.4 owl-axioms -/

/-- Header tags translated by the generic row `<Tag>(String Qualifiers)` as ontology
annotations; the others are consumed elsewhere (`ontology`, `data-version`: §5.0.2; `idspace`:
§5.9; `treat-xrefs-*`: §4.4.2; `owl-axioms`: §5.0.4) or have their own row (Observation 26). -/
def headerConsumed : List Text :=
  [obo! "ontology", obo! "data-version", obo! "import", obo! "remark", obo! "subsetdef",
   obo! "synonymtypedef", obo! "idspace", obo! "owl-axioms", obo! "property_value"] ++ macroTags

/-- §5.0.3 table "Mapping of Ontology Headers": axioms of one header clause. -/
def tHeaderAxioms (c : Ctx) (cl : Clause) : List Axiom :=
  if cl.tag == obo! "subsetdef" then
    match cl.vals with
    | [.id i, .str s] =>
      let ti := tId c i
      [.declAnnProp ti, .subAnnProp [] ti (tName c (obo! "subsetdef")),
       .annAssertion [] (tName c (obo! "name")) ti (strLit (unescape i)),
       .annAssertion [] (tName c (obo! "comment")) ti (strLit s)]
    | _ => []
  else if cl.tag == obo! "synonymtypedef" then
    let sup := match c.rd with
      | .printed => obo! "subsetdef"
      | .repaired => obo! "synonymtypedef"
    match cl.vals with
    | .id i :: .str s :: rest =>
      let ti := tId c i
      [.declAnnProp ti, .subAnnProp [] ti (tName c sup),
       .annAssertion [] (tName c (obo! "name")) ti (strLit s)] ++
      (match rest with
       | [.str sc] => [.annAssertion [] (tName c (obo! "hasScope")) ti (strLit sc)]
       | _ => [])
    | _ => []
  else []

/-- §5.0.3: ontology annotations of one header clause (`remark`, the generic row, and header
`property_value` read like the §5.6 row). -/
def tHeaderAnns (c : Ctx) (cl : Clause) : List Ann :=
  if cl.tag == obo! "remark" then
    match cl.vals with | [.str s] => [⟨tName c cl.tag, strLit s⟩] | _ => []
  else if cl.tag == obo! "property_value" then
    match cl.vals with
    | [.id r, .id e] => [⟨tId c r, .iri (tId c e)⟩]
    | [.id r, .str v, .id dt] => [⟨tId c r, .lit ⟨v, tDatatype c dt⟩⟩]
    | _ => []
  else if headerConsumed.contains cl.tag then []
  else match cl.vals with
    | [.str s] => [⟨tName c cl.tag, strLit s⟩]
    | [.id s] => [⟨tName c cl.tag, strLit (unescape s)⟩]
    | _ => []

/-- §5.0.4 "The values of all owl-axioms clauses are concatenated together (with newline
characters appended) in order of appearance in the document". -/
def owlAxiomsText (d : Doc) : Text :=
  ((d.headerWithTag (obo! "owl-axioms")).filterMap Clause.text1).foldl (fun acc v => acc ++ v ++ [cLF]) []

/-! ## §5.0.1 The ontology -/

/-- The context of a processed document (`none` if §5.9.3 finds no clear winner). -/
def mkCtx (rd : Reading) (d : Doc) : Option Ctx :=
  let spaces := headerIdspaces d
  match (d.headerWithTag (obo! "ontology")).head?.bind Clause.text1 with
  | none => none
  | some o =>
    (relMapOf spaces d.frames).map fun m => ⟨rd, tOntID o, spaces, m, d.frames⟩

/-- §5.0.1 "OBO-Doc(Header1...HeaderN Frame1..FrameM) ↦ Ontology(T^OntID(Header[@ontology],
Header[@data-version]) T^H(Header-1)...T^H(Header-N) T^F(Frame1)...T^F(FrameM) )", on a
processed document (§4); plus the §5.9.3 shorthand annotations and the §5.0.4 axioms. -/
def translate (tp : TParams) (d : Doc) : Option Ontology :=
  (mkCtx tp.rd d).bind fun c =>
    let ontV := ((d.headerWithTag (obo! "ontology")).head?.bind Clause.text1).getD []
    let ver := ((d.headerWithTag (obo! "data-version")).head?.bind Clause.text1).bind (tp.versionIRI ontV)
    let owlAx : Option (List Axiom) :=
      if (d.headerWithTag (obo! "owl-axioms")).isEmpty then some []
      else tp.fss predeclaredPrefixes (owlAxiomsText d)
    owlAx.map fun extra =>
      { iri := some c.ont, version := ver,
        imports := (d.headerWithTag (obo! "import")).filterMap Clause.text1,
        anns := d.header.flatMap (tHeaderAnns c),
        axioms := d.header.flatMap (tHeaderAxioms c) ++ d.frames.flatMap (tFrame c) ++
          shorthandAxioms c ++ extra }

/-! ## §5.10 Post-processing -/

mutual
/-- §5.10 table "Post-processing OWL2 DL" on a class expression: `ObjectExactCardinality(n P CE)`
and `ObjectMinCardinality(n P CE)` with `n>0` and `TransitiveProperty(P)` become
`SomeValuesFrom(P CE)`; `ObjectMaxCardinality(n P CE)` with `TransitiveProperty(P)` is removed
("-"): the result is `none` and the axiom is dropped (Observation 27). -/
def ppCE (tr : List IRI) : CE → Option CE
  | .cls i => some (.cls i)
  | .and l => (ppCEs tr l).map .and
  | .or l => (ppCEs tr l).map .or
  | .not x => (ppCE tr x).map .not
  | .some p x => (ppCE tr x).map (.some p)
  | .all p x => (ppCE tr x).map (.all p)
  | .hasValue p a => some (.hasValue p a)
  | .exact n p x => (ppCE tr x).map fun y => if n > 0 && tr.contains p then .some p y else .exact n p y
  | .min n p x => (ppCE tr x).map fun y => if n > 0 && tr.contains p then .some p y else .min n p y
  | .max n p x => if tr.contains p then none else (ppCE tr x).map (.max n p)
/-- §5.10 on a list of class expressions. -/
def ppCEs (tr : List IRI) : List CE → Option (List CE)
  | [] => some []
  | x :: xs => (ppCE tr x).bind fun y => (ppCEs tr xs).map (y :: ·)
end

/-- §5.10 on an axiom (`none`: removed). -/
def ppAxiom (tr : List IRI) : Axiom → Option Axiom
  | .subClassOf as a b => (ppCE tr a).bind fun a' => (ppCE tr b).map (.subClassOf as a')
  | .equivClasses as l => (ppCEs tr l).map (.equivClasses as)
  | .disjointClasses as l => (ppCEs tr l).map (.disjointClasses as)
  | .domain as p x => (ppCE tr x).map (.domain as p)
  | .range as p x => (ppCE tr x).map (.range as p)
  | .classAssertion as x a => (ppCE tr x).map fun y => .classAssertion as y a
  | ax => some ax

/-- §5.10: post-process an ontology. -/
def postProcess (o : Ontology) : Ontology :=
  let tr := o.axioms.filterMap fun ax => match ax with | .transitive _ p => some p | _ => none
  { o with axioms := o.axioms.filterMap (ppAxiom tr) }

/-! ## The whole pipeline -/

/-- Parse (§3), process and check (§4), translate (§5) and post-process (§5.10). -/
def oboToOwl (tp : TParams) (pp : ProcParams) (P : LexParams) (t : Text) : Option Ontology :=
  (parseDoc P t).bind fun d =>
    let d' := process pp d
    if structurallyValid tp.rd d' then (translate tp d').map postProcess else none

/-- The bridge ontology of the header macros (§4.4.2), translated. -/
def bridgeToOwl (tp : TParams) (pp : ProcParams) (P : LexParams) (t : Text) : Option Ontology :=
  (parseDoc P t).bind fun d => translate tp (bridgeDoc tp.rd (process pp d))

/-- Default processing parameters for the checks. -/
def examplePP : ProcParams := ⟨obo! "example", obo! "file:example.obo"⟩

/-- The default pipeline in a reading. -/
def run (rd : Reading) (t : Text) : Option (List Text) :=
  (oboToOwl (defaultTP rd) examplePP defaultLex t).map Ontology.shows

end Owl2Verify.SemWeb.Full.OboFormat
