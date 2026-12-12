import Owl2Verify.SemWeb.Full.FhirRdf.Model
/-!
  Owl2Verify.SemWeb.Full.FhirRdf.Serialize

  FHIR RDF (HL7 FHIR R5, 2.1.6.6), part 3 of 4: the mapping from FHIR content to an RDF graph
  and back.

  * `serialize`: 2.1.6.6.3.1 (resource identity, `fhir:nodeRole fhir:treeRoot`), 2.1.6.6.3.3
    (nested anonymous nodes), 2.1.6.6.3.4 (property names, choice elements carry their type),
    2.1.6.6.3.5 (repeating elements as RDF collections), 2.1.6.6.3.6 (primitive elements,
    `fhir:v`), 2.1.6.6.3.7 (references, optional `fhir:link`), 2.1.6.6.3.8 (inline resources
    as anonymous nodes), 2.1.6.6.3.9 (optional concept-IRI type on a Coding), 2.1.6.6.3.11 and
    2.1.6.6.3.12 (extensions; '_' prefix for modified classes and predicates).  Blank nodes
    are numbered depth first; a list cell is numbered before its item.
  * `ontologyHeader` (2.1.6.6.2 example), `modifierOntology` (2.1.6.6.3.12).
  * `focal`: 2.1.6.6.3.1 "The focal resource -- where to start when parsing".
  * `decode`: reading FHIR content back from a graph, given the FHIR definitions as a
    parameter (`Schema`); used to check the round trip of 2.1.6.6.5 on the examples.
  * Closed ShEx shapes reduced to their predicate sets (`ClosedShape`), enough to test the
    `<xhtml>` shape of `fhir.shex`.
  * General theorems: every literal is the object of `fhir:v` (2.1.6.6.3.6); every subject is
    the resource's IRI or a blank node (2.1.6.6.3.3); `fhir:nodeRole fhir:treeRoot` is asserted
    of the root only, and is asserted (2.1.6.6.3.1).
-/

namespace Owl2Verify.SemWeb.Full.FhirRdf

/-! ## Names -/

/-- The name of a kind used as an RDF class (`fhir:Quantity`, `fhir:string`); backbone
    elements have none. -/
def Kind.typeName : Kind → Option String
  | .primitive p => some p.name
  | .xhtml => some "xhtml"
  | .complex n => some n
  | .backbone => none
  | .resource n => some n

/-- Is an element a modified BackboneElement or BackboneType (2.1.6.6.3.12)? -/
def Elem.isModifiedBackbone (e : Elem) : Bool :=
  (match e.kind with
   | .backbone => true
   | .complex n => isBackboneType n
   | _ => false) && e.hasModifierExtension

/-- Does any item of a list carry a modified backbone? -/
def Elems.anyModifiedBackbone : Elems → Bool
  | .nil => false
  | .cons e rest => e.isModifiedBackbone || Elems.anyModifiedBackbone rest

/-- 2.1.6.6.3.12 "Any RDF predicate that references a modified BackboneElement or BackboneType
    is prefixed with a '_'".  For a repeating element the predicate is prefixed when any item
    is modified (Observation 13). -/
def Val.referencesModified : Val → Bool
  | .one e => e.isModifiedBackbone
  | .many es => es.anyModifiedBackbone

/-- 2.1.6.6.3.4 "fhir:status is spelled the same way regardless of whether it appears in an
    Observation, Diagnosis, or any other FHIR Resource": the predicate is the element name
    (for a choice element `value[x]`, the name without `[x]`), '_'-prefixed per 2.1.6.6.3.12. -/
def predName (name : String) (v : Val) : String :=
  if v.referencesModified then "_" ++ name else name

/-- 2.1.6.6.3.12 "The type of any DomainResource with any modifierExtension is prefixed with
    '_' in RDF." -/
def resourceClassName (name : String) (f : Fields) : String :=
  let modified := match f.get? "modifierExtension" with
    | some v => v.nonEmpty
    | none => false
  if isDomainResource name && modified then "_" ++ name else name

/-! ## Triples about one node -/

/-- Type of a resource node: `a fhir:Observation` (or `fhir:_Observation`). -/
def resourceTypeTriples (subj : Term) (k : Kind) (f : Fields) : List Triple :=
  match k with
  | .resource n => [⟨subj, rdfType, .iri (fhir (resourceClassName n f))⟩]
  | _ => []

/-- 2.1.6.6.3.1 "The focal resource ... is the resource with the relationship fhir:nodeRole to
    fhir:treeRoot". -/
def rootTriples (subj : Term) (isRoot : Bool) : List Triple :=
  if isRoot then [⟨subj, fhirNodeRole, .iri fhirTreeRoot⟩] else []

/-- 2.1.6.6.3.4 "In RDF, this is written fhir:value and the object asserts its type
    explicitly": `fhir:value [ a fhir:Quantity; ... ]`. -/
def choiceTypeTriples (subj : Term) (choice : Bool) (k : Kind) : List Triple :=
  if choice then
    match k with
    | .resource _ => []
    | k => match k.typeName with
      | some n => [⟨subj, rdfType, .iri (fhir n)⟩]
      | none => []
  else []

/-- 2.1.6.6.3.9 "specifying a concept IRI in an (optional) rdf:type assertion" on a Coding,
    computed by Appendix 1 from `Coding.system` and `Coding.code`. -/
def conceptTriples (E : Env) (subj : Term) (k : Kind) (f : Fields) : List Triple :=
  if E.addConcepts && k == .complex "Coding" then
    match f.primValue "system", f.primValue "code" with
    | some s, some c =>
      match conceptIri E s c with
      | .iri i => [⟨subj, rdfType, .iri i⟩]
      | _ => []
    | _, _ => []
  else []

/-- 2.1.6.6.3.7 "the (optional) fhir:link property", whose value is "determined by resolving
    the rules for resolving references" (parameter `Env.resolveRef`). -/
def linkTriples (E : Env) (subj : Term) (k : Kind) (f : Fields) : List Triple :=
  if E.addLinks && k == .complex "Reference" then
    match f.primValue "reference" with
    | some r =>
      match E.resolveRef r with
      | some u => [⟨subj, fhirLink, .iri u⟩]
      | none => []
    | none => []
  else []

/-- 2.1.6.6.3.6 "The actual value of the primitive type is represented as an RDF Literal using
    the fhir:v predicate"; "XHTML is represented as an escaped xsd:string". -/
def valueTriples (E : Env) (subj : Term) (k : Kind) (v : Option String) : List Triple :=
  match k, v with
  | .primitive p, some s => [⟨subj, fhirV, primLiteral E.policy p s⟩]
  | .xhtml, some s => [⟨subj, fhirV, .lit s none⟩]
  | _, _ => []

/-- All triples about one node other than its children. -/
def nodeTriples (E : Env) (subj : Term) (isRoot choice : Bool) (k : Kind) (v : Option String)
    (f : Fields) : List Triple :=
  resourceTypeTriples subj k f ++ rootTriples subj isRoot ++ choiceTypeTriples subj choice k ++
  conceptTriples E subj k f ++ linkTriples E subj k f ++ valueTriples E subj k v

/-! ## The serializer -/

mutual
/-- Serialise an element at node `subj`; `n` is the next free blank-node number. -/
def serElem (E : Env) (subj : Term) (isRoot choice : Bool) : Elem → Nat → List Triple × Nat
  | .mk k v f, n =>
    let r := serFields E subj f n
    (nodeTriples E subj isRoot choice k v f ++ r.1, r.2)
/-- Serialise the children of the node `subj`. -/
def serFields (E : Env) (subj : Term) : Fields → Nat → List Triple × Nat
  | .nil, n => ([], n)
  | .cons name ch val rest, n =>
    let r1 := serVal E subj (fhir (predName name val)) ch val n
    let r2 := serFields E subj rest r1.2
    (r1.1 ++ r2.1, r2.2)
/-- 2.1.6.6.3.3 "Content within a resource is always represented with anonymous nodes";
    2.1.6.6.3.5 "Elements that can repeat are represented with RDF lists". -/
def serVal (E : Env) (subj : Term) (p : String) (ch : Bool) : Val → Nat → List Triple × Nat
  | .one e, n =>
    let r := serElem E (.bnode n) false ch e (n + 1)
    (⟨subj, p, .bnode n⟩ :: r.1, r.2)
  | .many .nil, n => ([], n)
  | .many (.cons e rest), n =>
    let r := serElems E ch (.cons e rest) n
    (⟨subj, p, .bnode n⟩ :: r.1, r.2)
/-- An RDF collection whose first cell is blank node `n`. -/
def serElems (E : Env) (ch : Bool) : Elems → Nat → List Triple × Nat
  | .nil, n => ([], n)
  | .cons e rest, n =>
    let r := serElem E (.bnode (n + 1)) false ch e (n + 2)
    match rest with
    | .nil =>
      (⟨.bnode n, rdfFirst, .bnode (n + 1)⟩ :: ⟨.bnode n, rdfRest, .iri rdfNil⟩ :: r.1, r.2)
    | .cons e' rest' =>
      let r2 := serElems E ch (.cons e' rest') r.2
      (⟨.bnode n, rdfFirst, .bnode (n + 1)⟩ :: ⟨.bnode n, rdfRest, .bnode r.2⟩ :: (r.1 ++ r2.1),
        r2.2)
end

/-- 2.1.6.6.3.1 identity of a resource: "When a resource has a persistent identity ... that URL
    is its identity. Resources with no persistent identity (e.g. bundles from search results)
    have the identity of the root document -- "<>" in Turtle syntax" (the document IRI, a
    parameter). -/
inductive Identity where
  | persistent (url : String)
  | document (docIri : String)
  deriving DecidableEq, Repr

def Identity.term : Identity → Term
  | .persistent u => .iri u
  | .document d => .iri d

/-- The RDF graph of a resource (the root of the parse tree). -/
def serialize (E : Env) (id : Identity) (e : Elem) : Graph :=
  (serElem E id.term true false e 0).1

/-- 2.1.6.6.2 "Metadata to help OWL interpretation": `<doc> a owl:Ontology; owl:imports
    fhir:fhir.ttl; owl:versionIRI <doc>`. -/
def ontologyHeader (docIri : String) : Graph :=
  [⟨.iri docIri, rdfType, .iri owlOntology⟩,
   ⟨.iri docIri, owlImports, .iri (fhir "fhir.ttl")⟩,
   ⟨.iri docIri, owlVersionIRI, .iri docIri⟩]

/-- 2.1.6.6.3.12 "a fhir:modifierExtensionClass property that relates each unmodified resource
    class to its corresponding modified resource class" and "a fhir:modifierExtensionProperty
    property that relates each unmodified property to its corresponding modified property",
    over given lists of classes and properties (the full lists are in `fhir.ttl`). -/
def modifierOntology (classes props : List String) : Graph :=
  classes.map (fun c => ⟨.iri (fhir c), fhirModifierExtensionClass, .iri (fhir ("_" ++ c))⟩) ++
  props.map (fun p => ⟨.iri (fhir p), fhirModifierExtensionProperty, .iri (fhir ("_" ++ p))⟩)

/-! ## Reading a graph -/

/-- Subjects with `fhir:nodeRole fhir:treeRoot`, without repetition. -/
def treeRoots (g : Graph) : List Term :=
  g.foldl (fun acc t =>
    if t.p == fhirNodeRole && t.o == .iri fhirTreeRoot && !acc.contains t.s then acc ++ [t.s]
    else acc) []

/-- 2.1.6.6.3.1 "The focal resource -- where to start when parsing -- is the resource with the
    relationship fhir:nodeRole to fhir:treeRoot. If there is more than one node labeled as a
    'treeRoot' ..., it cannot be determined how to parse them as a single resource." -/
def focal (g : Graph) : Option Term :=
  match treeRoots g with
  | [t] => some t
  | _ => none

/-- Predicate–object pairs of a subject, in graph order. -/
def objectsOf (g : Graph) (s : Term) : List (String × Term) :=
  g.filterMap (fun t => if t.s == s then some (t.p, t.o) else none)

/-- The object of the first triple `(s, p, ?)`. -/
def objectOf (g : Graph) (s : Term) (p : String) : Option Term :=
  (g.find? (fun t => t.s == s && t.p == p)).map (·.o)

/-- Local name of an IRI in the FHIR namespace. -/
def fhirLocal (iri : String) : Option String :=
  if strStartsWith iri fhirNs then some (String.ofList (iri.toList.drop fhirNs.length)) else none

/-- Remove a leading '_' (2.1.6.6.3.12). -/
def stripUnderscore (n : String) : String :=
  match n.toList with
  | '_' :: rest => String.ofList rest
  | _ => n

/-- FHIR-namespace types of a node. -/
def fhirTypesOf (g : Graph) (s : Term) : List String :=
  (objectsOf g s).filterMap (fun po =>
    if po.1 == rdfType then
      match po.2 with
      | .iri i => fhirLocal i
      | _ => none
    else none)

/-- PARAMETER: the FHIR definitions (StructureDefinitions) a reader needs to rebuild content
    from RDF: for an element of a given kind and a child name, the child's type (fixed, choice,
    or an inline resource) and whether it repeats; and which type names are resources. -/
inductive FieldSpec where
  | fixed (k : Kind) (repeats : Bool)
  | choice (repeats : Bool)
  | inline (repeats : Bool)
  deriving DecidableEq, Repr

structure Schema where
  field : Kind → String → Option FieldSpec
  isResource : String → Bool

/-- The kind named by a type name. -/
def kindOfName (sch : Schema) (n : String) : Kind :=
  match PrimType.ofName n with
  | some p => .primitive p
  | none => if n == "xhtml" then .xhtml else if sch.isResource n then .resource n else .complex n

/-- The kind of a node from its first FHIR type ('_' removed). -/
def typeKind (sch : Schema) (g : Graph) (s : Term) : Option Kind :=
  (fhirTypesOf g s).head?.map (fun n => kindOfName sch (stripUnderscore n))

/-- The members of an RDF collection starting at `o` (fuel bounds its length). -/
def readList (g : Graph) : Nat → Term → Option (List Term)
  | 0, _ => none
  | fuel + 1, o =>
    if o == .iri rdfNil then some []
    else do
      let first ← objectOf g o rdfFirst
      let rest ← objectOf g o rdfRest
      let tl ← readList g fuel rest
      pure (first :: tl)

/-- Triples that are not children: types, the tree-root marker, the value, and the derived
    `fhir:link` of a Reference. -/
def isChildTriple (k : Kind) (p : String) : Bool :=
  !(p == rdfType || p == fhirNodeRole || p == fhirV || (p == fhirLink && k == .complex "Reference"))

/-- The value of a node (`fhir:v`). -/
def valueOf (g : Graph) (s : Term) : Option String :=
  match objectOf g s fhirV with
  | some (.lit lex _) => some lex
  | _ => none

/-- Read the element at node `s` of kind `k` (fuel bounds the depth). -/
def decodeNode (sch : Schema) (g : Graph) : Nat → Term → Kind → Option Elem
  | 0, _, _ => none
  | fuel + 1, s, k =>
    let entries := (objectsOf g s).filter (fun po => isChildTriple k po.1)
    let one (spec : FieldSpec) (o : Term) : Option Elem :=
      match spec with
      | .fixed k' _ => decodeNode sch g fuel o k'
      | .choice _ | .inline _ => do
        let k' ← typeKind sch g o
        decodeNode sch g fuel o k'
    let fields? : Option (List (String × Bool × Val)) := entries.mapM (fun po => do
      let nm ← fhirLocal po.1
      let name := stripUnderscore nm
      let spec ← sch.field k name
      let ch := match spec with
        | .choice _ => true
        | _ => false
      let rep := match spec with
        | .fixed _ r | .choice r | .inline r => r
      if rep then
        let cells ← readList g (g.length + 1) po.2
        let items ← cells.mapM (one spec)
        pure (name, ch, Val.many (Elems.ofList items))
      else
        let e ← one spec po.2
        pure (name, ch, Val.one e))
    fields?.map (fun fs => .mk k (valueOf g s) (Fields.ofList fs))

/-- Read the resource a graph represents, starting from its focal resource. -/
def decode (sch : Schema) (g : Graph) : Option Elem := do
  let r ← focal g
  let n ← (fhirTypesOf g r).head?
  decodeNode sch g (g.length + 1) r (.resource (stripUnderscore n))

/-! ## Closed ShEx shapes (only as far as needed for `fhir.shex` checks) -/

/-- A ShEx `CLOSED` shape reduced to the predicates it mentions: a node satisfies it only if
    all its outgoing triples use those predicates (cardinalities and value constraints are not
    modelled; ShEx is a separate specification). -/
structure ClosedShape where
  preds : List String

def satisfiesClosed (g : Graph) (s : Term) (sh : ClosedShape) : Bool :=
  (objectsOf g s).all (fun po => sh.preds.contains po.1)

/-- `fhir.shex`: `<xhtml> CLOSED { }`. -/
def xhtmlShape : ClosedShape := ⟨[]⟩

/-! ## General properties of the serializer -/

/-- Invariant of every emitted triple. -/
structure Good (root : Term) (t : Triple) : Prop where
  subj : t.s = root ∨ ∃ n, t.s = .bnode n
  lit : t.o.isLit = true → t.p = fhirV
  role : t.p = fhirNodeRole → t.o = .iri fhirTreeRoot → t.s = root

/-- A subject is the root or a blank node. -/
def SubjOk (root subj : Term) : Prop := subj = root ∨ ∃ n, subj = .bnode n

theorem rdfType_ne_role : rdfType ≠ fhirNodeRole := by decide
theorem fhirLink_ne_role : fhirLink ≠ fhirNodeRole := by decide
theorem fhirV_ne_role : fhirV ≠ fhirNodeRole := by decide
theorem rdfFirst_ne_role : rdfFirst ≠ fhirNodeRole := by decide
theorem rdfRest_ne_role : rdfRest ≠ fhirNodeRole := by decide

/-- A triple with an IRI object and a predicate other than `fhir:nodeRole` is good. -/
theorem good_iri (root s : Term) (p i : String) (hs : SubjOk root s) (hp : p ≠ fhirNodeRole) :
    Good root ⟨s, p, .iri i⟩ :=
  ⟨hs, by simp [Term.isLit], fun h => absurd h hp⟩

/-- An edge to a blank node is good. -/
theorem good_bnode (root s : Term) (p : String) (m : Nat) (hs : SubjOk root s) :
    Good root ⟨s, p, .bnode m⟩ :=
  ⟨hs, by simp [Term.isLit], fun _ h => by cases h⟩

theorem nodeTriples_good (E : Env) (root subj : Term) (isRoot ch : Bool) (k : Kind)
    (v : Option String) (f : Fields) (hs : SubjOk root subj) (hr : isRoot = true → subj = root) :
    ∀ t ∈ nodeTriples E subj isRoot ch k v f, Good root t := by
  intro t ht
  simp only [nodeTriples, List.mem_append] at ht
  rcases ht with ((((h | h) | h) | h) | h) | h
  · unfold resourceTypeTriples at h
    split at h <;> simp at h
    subst h; exact good_iri _ _ _ _ hs rdfType_ne_role
  · unfold rootTriples at h
    split at h <;> simp at h
    subst h
    rename_i hroot
    exact ⟨hs, by simp [Term.isLit], fun _ _ => hr hroot⟩
  · unfold choiceTypeTriples at h
    split at h
    · split at h
      · simp at h
      · split at h <;> simp at h
        subst h; exact good_iri _ _ _ _ hs rdfType_ne_role
    · simp at h
  · unfold conceptTriples at h
    split at h
    · split at h
      · split at h <;> simp at h
        subst h; exact good_iri _ _ _ _ hs rdfType_ne_role
      · simp at h
    · simp at h
  · unfold linkTriples at h
    split at h
    · split at h
      · split at h <;> simp at h
        subst h; exact good_iri _ _ _ _ hs fhirLink_ne_role
      · simp at h
    · simp at h
  · unfold valueTriples at h
    split at h <;> simp at h <;> subst h <;>
      exact ⟨hs, fun _ => rfl, fun h => absurd h fhirV_ne_role⟩

mutual
theorem serElem_good (E : Env) (root : Term) :
    (e : Elem) → (subj : Term) → (isRoot ch : Bool) → (n : Nat) → SubjOk root subj →
    (isRoot = true → subj = root) → ∀ t ∈ (serElem E subj isRoot ch e n).1, Good root t
  | .mk k v f, subj, isRoot, ch, n, hs, hr => by
    intro t ht
    simp only [serElem, List.mem_append] at ht
    rcases ht with h | h
    · exact nodeTriples_good E root subj isRoot ch k v f hs hr t h
    · exact serFields_good E root f subj n hs t h
theorem serFields_good (E : Env) (root : Term) :
    (f : Fields) → (subj : Term) → (n : Nat) → SubjOk root subj →
    ∀ t ∈ (serFields E subj f n).1, Good root t
  | .nil, _, _, _ => by intro t ht; simp [serFields] at ht
  | .cons name ch val rest, subj, n, hs => by
    intro t ht
    simp only [serFields, List.mem_append] at ht
    rcases ht with h | h
    · exact serVal_good E root val subj _ ch n hs t h
    · exact serFields_good E root rest subj _ hs t h
theorem serVal_good (E : Env) (root : Term) :
    (val : Val) → (subj : Term) → (p : String) → (ch : Bool) → (n : Nat) → SubjOk root subj →
    ∀ t ∈ (serVal E subj p ch val n).1, Good root t
  | .one e, subj, p, ch, n, hs => by
    intro t ht
    simp only [serVal, List.mem_cons] at ht
    rcases ht with h | h
    · subst h; exact good_bnode _ _ _ _ hs
    · exact serElem_good E root e (.bnode n) false ch (n + 1) (Or.inr ⟨n, rfl⟩)
        (by intro h; cases h) t h
  | .many .nil, _, _, _, _, _ => by intro t ht; simp [serVal] at ht
  | .many (.cons e rest), subj, p, ch, n, hs => by
    intro t ht
    simp only [serVal, List.mem_cons] at ht
    rcases ht with h | h
    · subst h; exact good_bnode _ _ _ _ hs
    · exact serElems_good E root (.cons e rest) ch n t h
theorem serElems_good (E : Env) (root : Term) :
    (es : Elems) → (ch : Bool) → (n : Nat) → ∀ t ∈ (serElems E ch es n).1, Good root t
  | .nil, _, _ => by intro t ht; simp [serElems] at ht
  | .cons e .nil, ch, n => by
    intro t ht
    simp only [serElems, List.mem_cons] at ht
    rcases ht with h | h | h
    · subst h; exact good_bnode _ _ _ _ (Or.inr ⟨n, rfl⟩)
    · subst h; exact good_iri _ _ _ _ (Or.inr ⟨n, rfl⟩) rdfRest_ne_role
    · exact serElem_good E root e (.bnode (n + 1)) false ch (n + 2) (Or.inr ⟨n + 1, rfl⟩)
        (by intro h; cases h) t h
  | .cons e (.cons e' rest'), ch, n => by
    intro t ht
    simp only [serElems, List.mem_cons, List.mem_append] at ht
    rcases ht with h | h | h | h
    · subst h; exact good_bnode _ _ _ _ (Or.inr ⟨n, rfl⟩)
    · subst h; exact good_bnode _ _ _ _ (Or.inr ⟨n, rfl⟩)
    · exact serElem_good E root e (.bnode (n + 1)) false ch (n + 2) (Or.inr ⟨n + 1, rfl⟩)
        (by intro h; cases h) t h
    · exact serElems_good E root (.cons e' rest') ch _ t h
end

/-- Every triple of a serialised resource satisfies `Good`. -/
theorem serialize_good (E : Env) (id : Identity) (e : Elem) :
    ∀ t ∈ serialize E id e, Good id.term t :=
  serElem_good E id.term e id.term true false 0 (Or.inl rfl) (fun _ => rfl)

/-- 2.1.6.6.3.6 "fhir:v is the only FHIR property that directly holds an RDF literal". -/
theorem serialize_literal_only_v (E : Env) (id : Identity) (e : Elem) :
    ∀ t ∈ serialize E id e, t.o.isLit = true → t.p = fhirV :=
  fun t ht => (serialize_good E id e t ht).lit

/-- 2.1.6.6.3.3 "Content within a resource is always represented with anonymous nodes ... Only
    FHIR Resource nodes can be IRIs": every subject is the resource's identity or a blank node. -/
theorem serialize_subjects (E : Env) (id : Identity) (e : Elem) :
    ∀ t ∈ serialize E id e, t.s = id.term ∨ ∃ n, t.s = .bnode n :=
  fun t ht => (serialize_good E id e t ht).subj

/-- 2.1.6.6.3.1: only the root carries `fhir:nodeRole fhir:treeRoot`. -/
theorem serialize_treeRoot_only_root (E : Env) (id : Identity) (e : Elem) :
    ∀ t ∈ serialize E id e, t.p = fhirNodeRole → t.o = .iri fhirTreeRoot → t.s = id.term :=
  fun t ht => (serialize_good E id e t ht).role

/-- 2.1.6.6.3.1: the root does carry `fhir:nodeRole fhir:treeRoot`. -/
theorem serialize_has_treeRoot (E : Env) (id : Identity) (e : Elem) :
    ⟨id.term, fhirNodeRole, .iri fhirTreeRoot⟩ ∈ serialize E id e := by
  cases e with
  | mk k v f =>
    simp [serialize, serElem, nodeTriples, rootTriples]

/-- Hence `treeRoots` of a serialised resource is exactly its identity. -/
theorem treeRoots_sub (g : Graph) (r : Term)
    (h : ∀ t ∈ g, t.p = fhirNodeRole → t.o = .iri fhirTreeRoot → t.s = r) :
    ∀ x ∈ treeRoots g, x = r := by
  unfold treeRoots
  have key : ∀ (l : List Triple) (acc : List Term), (∀ x ∈ acc, x = r) → (∀ t ∈ l, t ∈ g) →
      ∀ x ∈ l.foldl (fun acc t =>
        if t.p == fhirNodeRole && t.o == .iri fhirTreeRoot && !acc.contains t.s then acc ++ [t.s]
        else acc) acc, x = r := by
    intro l
    induction l with
    | nil => intro acc hacc _; simpa using hacc
    | cons t ts ih =>
      intro acc hacc hl
      simp only [List.foldl]
      apply ih
      · split
        · rename_i hc
          intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | hx
          · exact hacc x hx
          · simp only [Bool.and_eq_true, beq_iff_eq] at hc
            subst hx; exact h t (hl t (by simp)) hc.1.1 hc.1.2
        · exact hacc
      · intro t' ht'; exact hl t' (by simp [ht'])
  exact key g [] (by simp) (fun t ht => ht)

theorem treeRoots_mem (g : Graph) (r : Term) (h : ⟨r, fhirNodeRole, .iri fhirTreeRoot⟩ ∈ g) :
    r ∈ treeRoots g := by
  unfold treeRoots
  have key : ∀ (l : List Triple) (acc : List Term),
      (r ∈ acc ∨ ⟨r, fhirNodeRole, .iri fhirTreeRoot⟩ ∈ l) →
      r ∈ l.foldl (fun acc t =>
        if t.p == fhirNodeRole && t.o == .iri fhirTreeRoot && !acc.contains t.s then acc ++ [t.s]
        else acc) acc := by
    intro l
    induction l with
    | nil => intro acc h; simpa using h
    | cons t ts ih =>
      intro acc hh
      simp only [List.foldl]
      apply ih
      rcases hh with hh | hh
      · left; split <;> simp_all
      · simp only [List.mem_cons] at hh
        rcases hh with hh | hh
        · left; subst hh
          split
          · simp
          · rename_i hc
            simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_true',
              Bool.not_eq_false] at hc
            simpa using hc
        · right; exact hh
  exact key g [] (Or.inr h)

/-- 2.1.6.6.3.1: a serialised resource has exactly one tree root, its identity, so its focal
    resource is determined. -/
theorem focal_serialize (E : Env) (id : Identity) (e : Elem) :
    focal (serialize E id e) = some id.term := by
  have hsub := treeRoots_sub _ _ (serialize_treeRoot_only_root E id e)
  have hmem := treeRoots_mem _ _ (serialize_has_treeRoot E id e)
  have hnd : (treeRoots (serialize E id e)).Nodup := by
    unfold treeRoots
    have key : ∀ (l : List Triple) (acc : List Term), acc.Nodup →
        (l.foldl (fun acc t =>
          if t.p == fhirNodeRole && t.o == .iri fhirTreeRoot && !acc.contains t.s then
            acc ++ [t.s] else acc) acc).Nodup := by
      intro l
      induction l with
      | nil => intro acc h; simpa using h
      | cons t ts ih =>
        intro acc hacc
        simp only [List.foldl]
        apply ih
        split
        · rename_i hc
          have hnot : t.s ∉ acc := by
            intro hm
            simp at hc
            exact hc.2 hm
          rw [List.nodup_append]
          refine ⟨hacc, by simp, ?_⟩
          intro a ha b hb
          simp at hb; subst hb
          intro hab; subst hab
          simp_all
        · exact hacc
    exact key _ [] List.nodup_nil
  unfold focal
  match h : treeRoots (serialize E id e), hmem, hsub, hnd with
  | [], hm, _, _ => simp at hm
  | [x], hm, hs, _ => simp at hm; subst hm; rfl
  | x :: y :: rest, hm, hs, hn =>
    have hx := hs x (by simp)
    have hy := hs y (by simp)
    subst hx
    simp at hn
    exact absurd hy (fun e => hn.1.1 e.symm)

end Owl2Verify.SemWeb.Full.FhirRdf
