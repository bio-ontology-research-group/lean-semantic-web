import Owl2Verify.SemWeb.Full.FhirRdf.Basics
/-!
  Owl2Verify.SemWeb.Full.FhirRdf.Model

  FHIR RDF (HL7 FHIR R5, 2.1.6.6), part 2 of 4:

  * the abstract FHIR content the RDF form represents (the information model shared with the
    XML and JSON forms, 2.1.6.6.5): elements with a kind (primitive, xhtml, complex datatype,
    backbone element, resource), an optional primitive value and named child elements, single
    or repeating;
  * well-formedness conditions the page and the Datatypes page state in prose ("Nodes are
    never empty", "fhir:v ... can never be empty", lexical validity, where modifier extensions
    may occur, repeating elements);
  * the environment of parameters (typing policy, reference resolution, the HL7 IRI-stem
    registry, IRI syntax);
  * Appendix 1 (2.1.6.6.7): the Concept IRI algorithm, with the IRI-safe encoding of R2RML
    7.3 (copied from the R2RML translation, not imported);
  * Appendix 2 (2.1.6.6.8): the rules for IRI stems and the registration records.
-/

namespace Owl2Verify.SemWeb.Full.FhirRdf

/-! ## FHIR content (2.1.6.6.1, 2.1.6.6.5) -/

/-- What kind of FHIR element a node is. -/
inductive Kind where
  /-- An element of a primitive type (2.1.28.0.1). -/
  | primitive (p : PrimType)
  /-- The special type xhtml ("XHTML is represented as an escaped xsd:string"). -/
  | xhtml
  /-- A complex datatype (Quantity, Coding, Reference, Extension, Narrative, Timing, ...). -/
  | complex (name : String)
  /-- A BackboneElement (an element defined inside a resource, with no type name). -/
  | backbone
  /-- A resource (Observation, Patient, Medication, ...). -/
  | resource (name : String)
  deriving DecidableEq, Repr

mutual
/-- A FHIR element: its kind, its primitive value (lexical form) if any, and its children. -/
inductive Elem where
  | mk (kind : Kind) (value : Option String) (fields : Fields)
/-- The named children of an element, in order.  `choice` marks a choice element (`value[x]`),
    whose type is recorded in the RDF (2.1.6.6.3.4). -/
inductive Fields where
  | nil
  | cons (name : String) (choice : Bool) (v : Val) (rest : Fields)
/-- A child is a single element, or a repeating element with its items in order. -/
inductive Val where
  | one (e : Elem)
  | many (es : Elems)
/-- A list of elements. -/
inductive Elems where
  | nil
  | cons (e : Elem) (rest : Elems)
end

deriving instance Repr for Elem, Fields, Val, Elems

mutual
def Elem.decEq : (a b : Elem) → Decidable (a = b)
  | .mk k1 v1 f1, .mk k2 v2 f2 =>
    if hk : k1 = k2 then
      if hv : v1 = v2 then
        match Fields.decEq f1 f2 with
        | isTrue hf => isTrue (by subst hk hv hf; rfl)
        | isFalse hf => isFalse (by intro h; cases h; exact hf rfl)
      else isFalse (by intro h; cases h; exact hv rfl)
    else isFalse (by intro h; cases h; exact hk rfl)
def Fields.decEq : (a b : Fields) → Decidable (a = b)
  | .nil, .nil => isTrue rfl
  | .nil, .cons .. => isFalse (by intro h; cases h)
  | .cons .., .nil => isFalse (by intro h; cases h)
  | .cons n1 c1 v1 r1, .cons n2 c2 v2 r2 =>
    if hn : n1 = n2 then
      if hc : c1 = c2 then
        match Val.decEq v1 v2 with
        | isTrue hv =>
          match Fields.decEq r1 r2 with
          | isTrue hr => isTrue (by subst hn hc hv hr; rfl)
          | isFalse hr => isFalse (by intro h; cases h; exact hr rfl)
        | isFalse hv => isFalse (by intro h; cases h; exact hv rfl)
      else isFalse (by intro h; cases h; exact hc rfl)
    else isFalse (by intro h; cases h; exact hn rfl)
def Val.decEq : (a b : Val) → Decidable (a = b)
  | .one e1, .one e2 =>
    match Elem.decEq e1 e2 with
    | isTrue h => isTrue (by subst h; rfl)
    | isFalse h => isFalse (by intro h'; cases h'; exact h rfl)
  | .many l1, .many l2 =>
    match Elems.decEq l1 l2 with
    | isTrue h => isTrue (by subst h; rfl)
    | isFalse h => isFalse (by intro h'; cases h'; exact h rfl)
  | .one _, .many _ => isFalse (by intro h; cases h)
  | .many _, .one _ => isFalse (by intro h; cases h)
def Elems.decEq : (a b : Elems) → Decidable (a = b)
  | .nil, .nil => isTrue rfl
  | .nil, .cons .. => isFalse (by intro h; cases h)
  | .cons .., .nil => isFalse (by intro h; cases h)
  | .cons e1 r1, .cons e2 r2 =>
    match Elem.decEq e1 e2 with
    | isTrue he =>
      match Elems.decEq r1 r2 with
      | isTrue hr => isTrue (by subst he hr; rfl)
      | isFalse hr => isFalse (by intro h; cases h; exact hr rfl)
    | isFalse he => isFalse (by intro h; cases h; exact he rfl)
end

instance : DecidableEq Elem := Elem.decEq
instance : DecidableEq Fields := Fields.decEq

/-- Accessors. -/
def Elem.kind : Elem → Kind | .mk k _ _ => k
def Elem.value : Elem → Option String | .mk _ v _ => v
def Elem.fields : Elem → Fields | .mk _ _ f => f

/-- Look up the first child with a given name. -/
def Fields.get? (n : String) : Fields → Option Val
  | .nil => none
  | .cons m _ v rest => if m == n then some v else Fields.get? n rest

/-- Is the fields list empty? -/
def Fields.isNil : Fields → Bool
  | .nil => true
  | .cons .. => false

/-- Names of the children, in order. -/
def Fields.names : Fields → List String
  | .nil => []
  | .cons n _ _ rest => n :: rest.names

/-- Convert between `Fields` and lists of entries (used by the parser). -/
def Fields.ofList : List (String × Bool × Val) → Fields
  | [] => .nil
  | (n, c, v) :: rest => .cons n c v (Fields.ofList rest)
def Elems.ofList : List Elem → Elems
  | [] => .nil
  | e :: rest => .cons e (Elems.ofList rest)

/-- The primitive value of a single primitive child (`Coding.system`, `Reference.reference`). -/
def Fields.primValue (n : String) (f : Fields) : Option String :=
  match f.get? n with
  | some (.one (.mk (.primitive _) (some v) _)) => some v
  | _ => none

/-- A child with a non-empty list or a single element. -/
def Val.nonEmpty : Val → Bool
  | .one _ => true
  | .many .nil => false
  | .many (.cons ..) => true

/-- 2.1.6.6.3.12 "FHIR allows modifierExtensions on DomainResources, BackboneElements and
    BackboneTypes"; Datatypes 2.1.28.0: "only the following datatypes may include Modifier
    Extensions: Timing, Dosage, ElementDefinition". -/
def isBackboneType (name : String) : Bool :=
  name == "Timing" || name == "Dosage" || name == "ElementDefinition"

/-- Does an element carry at least one modifier extension? -/
def Elem.hasModifierExtension (e : Elem) : Bool :=
  match e.fields.get? "modifierExtension" with
  | some v => v.nonEmpty
  | none => false

/-- PARAMETER (FHIR resource definitions): is a resource type a DomainResource?  In R5 every
    resource except Binary, Bundle and Parameters is (the resource list is not transcribed). -/
def isDomainResource (name : String) : Bool :=
  !(name == "Binary" || name == "Bundle" || name == "Parameters")

/-- May an element of this kind carry `modifierExtension`? -/
def Kind.mayHaveModifierExtension : Kind → Bool
  | .resource n => isDomainResource n
  | .backbone => true
  | .complex n => isBackboneType n
  | _ => false

/-! ### Well-formedness (prose constraints) -/

mutual
/-- Well-formedness of FHIR content as far as the RDF page and the Datatypes page state it:

    * 2.1.6.6.1 "Nodes are never empty. If an element is present in the resource, it SHALL
      have properties as defined for its type, or 1 or more extensions" (a value or at least
      one child);
    * 2.1.6.6.3.6 "The fhir:v property can never be empty": a value has at least one character;
      and it is a valid lexical form of the primitive type, without outer white space unless a
      string (2.1.28.0.1, 2.1.28.0.1.1);
    * only primitive and xhtml elements have a value;
    * 2.1.6.6.3.12 / 2.1.28.0: modifier extensions only where allowed;
    * a repeating element present in the content has at least one item. -/
def Elem.wf : Elem → Bool
  | .mk k v f =>
    (v.isSome || !f.isNil) &&
    (match k, v with
     | .primitive p, some s => !s.isEmpty && lexValid p s && noOuterWs p s
     | .xhtml, some s => !s.isEmpty
     | _, none => true
     | _, some _ => false) &&
    (k.mayHaveModifierExtension || (f.get? "modifierExtension").isNone) &&
    Fields.wf f
def Fields.wf : Fields → Bool
  | .nil => true
  | .cons _ _ v rest => v.nonEmpty && Val.wf v && Fields.wf rest
def Val.wf : Val → Bool
  | .one e => Elem.wf e
  | .many es => Elems.wf es
def Elems.wf : Elems → Bool
  | .nil => true
  | .cons e rest => Elem.wf e && Elems.wf rest
end

/-- 2.1.6.6.1 "The R! denotes that a relationship is mandatory: it must be present (or in an
    array, at least one item must be present)." -/
def mandatoryPresent (f : Fields) (n : String) : Bool :=
  match f.get? n with
  | some v => v.nonEmpty
  | none => false

/-! ## Case sensitivity (2.1.6.6.3.2) -/

/-- ASCII lower case. -/
def lowerStr (s : String) : String := String.ofList (s.toList.map Char.toLower)

/-- 2.1.6.6.3.2 "FHIR avoids confusion by assuring that there are no predicates that differ
    only in case": over a vocabulary of property names (the full FHIR vocabulary of
    `fhir.ttl` is a parameter), no two distinct names have the same lower case. -/
def noCaseClash : List String → Bool
  | [] => true
  | n :: rest => rest.all (fun m => m == n || lowerStr m != lowerStr n) && noCaseClash rest

/-! ## Environment of parameters -/

/-- PARAMETERS of the RDF mapping:

    * `policy`: the choice of `fhir:v` datatype (2.1.6.6.3.6, `TypingPolicy`);
    * `resolveRef`: "the rules for resolving references for the various reference types to a
      literal URL that refers to the correct content in the local RDF context"
      (2.1.6.6.3.7; the References page is not transcribed);
    * `stems`: the IRI stems defined for a `Coding.system` "in the HL7 Terminology website"
      (2.1.6.6.3.10, Appendix 1); a list, since nothing says there is only one;
    * `isAbsoluteIri`, `isIri`: RFC 3987 `absolute-IRI` and `IRI` syntax;
    * `addLinks`, `addConcepts`: whether the optional `fhir:link` (2.1.6.6.3.7) and the
      optional concept-IRI `rdf:type` (2.1.6.6.3.9) are generated. -/
structure Env where
  policy : TypingPolicy
  resolveRef : String → Option String
  stems : String → List String
  isAbsoluteIri : String → Bool
  isIri : String → Bool
  addLinks : Bool
  addConcepts : Bool

/-! ## Appendix 1 (2.1.6.6.7): Algorithm for creating a Concept IRI -/

/-- RFC 3987 `ucschar` (quoted in Appendix 1). -/
def isUcschar (n : Nat) : Bool :=
  (0xA0 ≤ n && n ≤ 0xD7FF) || (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFEF) ||
  (n ≥ 0x10000 && n ≤ 0xEFFFD && n % 0x10000 ≤ 0xFFFD &&
    !(n / 0x10000 == 0xE && n % 0x10000 < 0x1000))

/-- RFC 3987 `iunreserved = ALPHA / DIGIT / "-" / "." / "_" / "~" / ucschar`. -/
def isIunreserved (c : Char) : Bool :=
  isAsciiAlpha c || isDig c || c == '-' || c == '.' || c == '_' || c == '~' || isUcschar c.toNat

/-- Upper-case hexadecimal digit. -/
def hexUpper (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- RFC 3986 percent-encoding of one octet. -/
def pctOctet (b : UInt8) : String :=
  "%" ++ (hexUpper (b.toNat / 16)).toString ++ (hexUpper (b.toNat % 16)).toString

/-- Appendix 1, quoting R2RML 7.3: "The IRI-safe version of a string is obtained by applying
    the following transformation to any character that is not in the iunreserved production
    in [RFC3987]: 1. Convert the character to a sequence of one or more octets using UTF-8
    [RFC3629] 2. Percent-encode each octet [RFC3986]". -/
def iriSafe (s : String) : String :=
  String.join (s.toList.map fun c =>
    if isIunreserved c then c.toString
    else String.join ((String.utf8EncodeChar c).map pctOctet))

/-- 2.1.6.6.7 special stem "urn:ietf:rfc:3987". -/
def rfc3987Stem : String := "urn:ietf:rfc:3987"

/-- Outcome of the Concept IRI algorithm. -/
inductive ConceptIriResult where
  /-- "If no IRI Stem is defined for s ..., then conceptIRI is undefined. Halt." -/
  | undefined
  /-- The concept IRI. -/
  | iri (s : String)
  /-- The special case applies but "c MUST be a syntactically valid absolute-IRI" fails. -/
  | invalidCode
  deriving DecidableEq, Repr

/-- 2.1.6.6.7 for one chosen stem `iStem`:
    "As a special case, if iStem equals urn:ietf:rfc:3987, then conceptIRI is c, and c MUST be a
    syntactically valid absolute-IRI ... Halt."  Otherwise "conceptIRI is the result of
    concatenating iStem and cSafe. Halt." -/
def conceptIriWithStem (isAbs : String → Bool) (iStem c : String) : ConceptIriResult :=
  if iStem == rfc3987Stem then (if isAbs c then .iri c else .invalidCode)
  else .iri (iStem ++ iriSafe c)

/-- 2.1.6.6.7, deterministic reading: "Let iStem be an IRI Stem that is defined for s" — the
    first registered stem is taken (Observation 9). -/
def conceptIri (E : Env) (s c : String) : ConceptIriResult :=
  match E.stems s with
  | [] => .undefined
  | iStem :: _ => conceptIriWithStem E.isAbsoluteIri iStem c

/-- 2.1.6.6.7, relational reading: `r` is a result of the algorithm for some registered stem. -/
def ConceptIriOf (E : Env) (s c : String) (r : ConceptIriResult) : Prop :=
  (E.stems s = [] ∧ r = .undefined) ∨
  (∃ iStem ∈ E.stems s, r = conceptIriWithStem E.isAbsoluteIri iStem c)

theorem conceptIri_of (E : Env) (s c : String) : ConceptIriOf E s c (conceptIri E s c) := by
  unfold conceptIri ConceptIriOf
  cases h : E.stems s with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons a rest => exact Or.inr ⟨a, by simp, rfl⟩

/-- Characters in `iunreserved` are left alone by `iriSafe`. -/
theorem iriSafe_unreserved (s : String) (h : s.toList.all isIunreserved = true) :
    iriSafe s = String.join (s.toList.map Char.toString) := by
  unfold iriSafe
  congr 1
  apply List.map_congr_left
  intro c hc
  have : isIunreserved c = true := List.all_eq_true.mp h c hc
  simp [this]

/-! ## Appendix 2 (2.1.6.6.8): IRI stems -/

/-- RFC 3987 / RFC 3986 `gen-delims = ":" / "/" / "?" / "#" / "[" / "]" / "@"`. -/
def isGenDelim (c : Char) : Bool :=
  c == ':' || c == '/' || c == '?' || c == '#' || c == '[' || c == ']' || c == '@'

/-- `sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "="`. -/
def isSubDelim (c : Char) : Bool :=
  c == '!' || c == '$' || c == '&' || c == '\'' || c == '(' || c == ')' || c == '*' ||
  c == '+' || c == ',' || c == ';' || c == '='

/-- "The IRI stem SHOULD end with a delimiter character (one of the gen-delims or sub-delims
    productions ... or one of the characters "-", ".", "_" or "~")". -/
def endsWithDelimiter (stem : String) : Bool :=
  match stem.toList.reverse with
  | c :: _ => isGenDelim c || isSubDelim c || c == '-' || c == '.' || c == '_' || c == '~'
  | [] => false

/-- A `scheme ":"` prefix: RFC 3986 `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )`. -/
def hasScheme (s : String) : Bool :=
  match s.toList with
  | c :: rest =>
    isAsciiAlpha c &&
      (let rec go : List Char → Bool
         | [] => false
         | ':' :: _ => true
         | d :: ds => (isAsciiAlpha d || isDig d || d == '+' || d == '-' || d == '.') && go ds
       go rest)
  | [] => false

/-- "This means that the IRI stem MUST start with a "scheme:" string ... followed by an
    authority": read literally, `scheme "://"` (an RFC 3986 authority starts with `//`).
    Observation 10: the page's own examples `doi:10.1111/` and `urn:loinc.org:` fail this. -/
def hasSchemeAndAuthority (s : String) : Bool :=
  hasScheme s &&
    (let rec afterColon : List Char → List Char
       | [] => []
       | ':' :: r => r
       | _ :: r => afterColon r
     startsWithL (afterColon s.toList) "//".toList)

/-- Appendix 2 requirements on an IRI stem: "MUST be in the form of an IRI as defined by the IRI
    production in RFC 3987" (parameter `isIri`) and "SHOULD end with a delimiter". -/
structure StemCheck where
  isIri : Bool
  endsWithDelimiter : Bool
  deriving DecidableEq, Repr

def checkStem (E : Env) (stem : String) : StemCheck :=
  ⟨E.isIri stem, endsWithDelimiter stem⟩

/-- Appendix 2 provenance rule: "The IRI stem SHOULD be taken from an official publication of
    the organization that publishes the terminology ... If no such IRI stem is defined by the
    organization, and the organization fails to define or endorse one even after repeated
    requests, and the organization appears unlikely to define one in the foreseeable future,
    then a community-defined IRI stem MAY be registered." -/
inductive StemSource where
  | official
  | community (orgDefinesNone : Bool) (orgRefusedAfterRequests : Bool) (orgUnlikely : Bool)
  deriving DecidableEq, Repr

/-- A community stem is permitted only when all three conditions hold. -/
def StemSource.permitted : StemSource → Bool
  | .official => true
  | .community a b c => a && b && c

/-- Appendix 2: "Record the IRI stem in a CodeSystem by adding an identifier with: system:
    urn:ietf:rfc:3987; type: Coding with system=http://terminology.hl7.org/CodeSystem/v2-0203
    and code="IRISTEM"; value: [the IRI stem]; period: [optionally ...]; assigner: display:
    [documentation of the provenance of the IRI stem]". -/
structure CodeSystemStemIdentifier where
  system : String
  typeSystem : String
  typeCode : String
  value : String
  period : Option (String × String)
  assignerDisplay : String
  deriving DecidableEq, Repr

def CodeSystemStemIdentifier.wf (r : CodeSystemStemIdentifier) : Bool :=
  r.system == rfc3987Stem && r.typeSystem == "http://terminology.hl7.org/CodeSystem/v2-0203" &&
  r.typeCode == "IRISTEM" && !r.value.isEmpty && !r.assignerDisplay.isEmpty

/-- Appendix 2: "Record the IRI stem in a NamingSystem by adding a uniqueId with: type:
    iri-stem; value; period (optional); comment: [documentation of the provenance]; preferred:
    false; authoritative: [true if this IRI stem is officially recognized ...]". -/
structure NamingSystemStemUniqueId where
  type : String
  value : String
  period : Option (String × String)
  comment : String
  preferred : Bool
  authoritative : Bool
  deriving DecidableEq, Repr

def NamingSystemStemUniqueId.wf (r : NamingSystemStemUniqueId) : Bool :=
  r.type == "iri-stem" && !r.value.isEmpty && !r.comment.isEmpty && !r.preferred

/-- "The IRI stem SHOULD be added to both the NamingSystem and the CodeSystem" (with the same
    stem); "authoritative" is true exactly for officially recognised stems. -/
def stemRegistrationConsistent (cs : CodeSystemStemIdentifier) (ns : NamingSystemStemUniqueId)
    (src : StemSource) : Bool :=
  cs.wf && ns.wf && cs.value == ns.value && src.permitted &&
    ns.authoritative == (src == .official)

end Owl2Verify.SemWeb.Full.FhirRdf
