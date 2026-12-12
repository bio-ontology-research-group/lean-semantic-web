import Owl2Verify.SemWeb.Full.XsdDatatypes.Components

/-!
# XSD 1.1 Part 2 — XML representation of Simple Type Definitions and facets (completion pass)

* 4.1.2 the `<simpleType>`, `<restriction>`, `<list>`, `<union>` elements as abstract syntax, and
  the property mapping to Simple Type Definition components;
* 4.1.3 the three Schema Representation Constraints;
* 4.3.x.2 the XML representation of every constraining facet (`<length>` … `<explicitTimezone>`,
  `<assertion>`), with 4.3.4.3 "Pattern value" and 4.3.5.3 "Enumeration value";
* the mapping of a whole set of top-level `<simpleType>` elements to a schema, resolving
  references by name, with every component constraint checked.

Modelling choices: the XML is given as abstract syntax (elements with their attributes; the
XML parser, `id`, annotations and foreign attributes are not modelled); QName-valued attributes
(`base`, `itemType`, `memberTypes`) are given as the names of definitions in the schema (QName
resolution against namespace bindings is Part 1's); anonymous definitions get generated names
starting with '#'. The rule that a facet other than pattern, enumeration and assertion appears at
most once in a step is Part 1's ("Single Facet Value"); Appendix B states it in a comment.
-/

namespace Owl2Verify.SemWeb.Full.XsdDatatypes

/-- A facet element information item (4.3.x.2): its kind (the element name; `assertions` stands
for `<assertion>`), its `value` attribute (the `test` attribute for `<assertion>`), and its `fixed`
attribute if present. -/
structure XFacet where
  kind : FacetKind
  value : String
  fixed : Option String := none

/-- 4.1.2 "XML Representation Summary: simpleType Element Information Item et al.": a
`<simpleType>` with its `name` and `final` attributes and one of the three alternatives:
`<restriction base?>` with an optional `<simpleType>` child and facet children; `<list itemType?>`
with an optional `<simpleType>` child; `<union memberTypes?>` with `<simpleType>` children. -/
inductive XSimpleType where
  | restriction (name final base : Option String) (inline : Option XSimpleType) (facets : List XFacet)
  | list (name final itemType : Option String) (inline : Option XSimpleType)
  | union (name final : Option String) (memberTypes : Option (List String)) (inline : List XSimpleType)

/-- The `name` attribute. -/
def XSimpleType.name : XSimpleType → Option String
  | .restriction n .. | .list n .. | .union n .. => n

/-- The `final` attribute. -/
def XSimpleType.final : XSimpleType → Option String
  | .restriction _ f .. | .list _ f .. | .union _ f .. => f

/-- Why a mapping failed: a reference to a definition not (yet) in the schema, or an error. -/
inductive MapError where
  | unresolved (n : String)
  | error (msg : String)
  deriving Repr, DecidableEq

/-- Everything the mapping depends on: the validation environment (for facet values), the
`targetNamespace` and `finalDefault` attributes of the `<schema>` element, and the user option of
G.4.2.4. -/
structure XmlEnv where
  env : ValidationEnv
  targetNamespace : Option String := none
  finalDefault : String := ""
  unknownBlocksAreErrors : Bool := false

/-- Resolve a name in the schema. -/
def resolve (S : Schema) (n : String) : Except MapError STD :=
  match S.lookup n with
  | some T => .ok T
  | none => .error (.unresolved n)

/-- Validate an attribute value against a named built-in (for `value = nonNegativeInteger`,
`fixed = boolean` and the like). -/
def builtinValue (X : XmlEnv) (n : String) (v : String) : Option SimpleValue :=
  match builtinSchema.lookup n with
  | some T => validateLiteral X.env builtinSchema T v.toList
  | none => none

/-- `fixed = boolean : false`: "The actual value of the fixed [attribute], if present, otherwise
false". -/
def mapFixed (X : XmlEnv) : Option String → Except MapError Bool
  | none => .ok false
  | some s => match builtinValue X "boolean" s with
    | some (.atom (.boolean b)) => .ok b
    | _ => .error (.error "fixed is not a boolean")

/-- `value = nonNegativeInteger` (length, minLength, maxLength, fractionDigits) or
`positiveInteger` (totalDigits, 4.3.11.1 "An xs:positiveInteger value"). -/
def mapNat (X : XmlEnv) (ty : String) (s : String) : Except MapError Nat :=
  match builtinValue X ty s with
  | some (.atom (.decimal q)) => .ok q.num.toNat
  | _ => .error (.error s!"value is not a {ty}")

/-- Join pattern values "in order, separated by '|', so forming a single regular expression with
multiple ·branches·" (4.3.4.2). -/
def joinBranches : List Str → Str
  | [] => []
  | [x] => x
  | x :: xs => x ++ '|' :: joinBranches xs

/-- 4.3.x.2 the facet components corresponding to the facet children of one `<restriction>` with
{base type definition} `B`:
* length / minLength / maxLength / fractionDigits: "{value} The actual value of the value
  [attribute]" (a nonNegativeInteger), totalDigits a positiveInteger; "{fixed} The actual value of
  the fixed [attribute], if present, otherwise false";
* pattern (4.3.4.2): "If there is only one <pattern> ... the actual value of its value [attribute]
  ... otherwise the concatenation ... separated by '|'", subject to 4.3.4.3 Pattern value;
* enumeration (4.3.5.2): "a set of the actual values of all the <enumeration> [children]'s value
  [attributes], interpreted as instances of the {base type definition}", subject to 4.3.5.3
  "The normalized value of the value [attribute] must be Datatype Valid (§4.1.4) with respect to
  the {base type definition}";
* whiteSpace: "value = (collapse | preserve | replace)";
* maxInclusive / maxExclusive / minExclusive / minInclusive: "{value} must be equal to some value in
  the ·value space· of {base type definition}" (validated against `B`);
* assertion (4.3.13.2): the {test}s, in document order;
* explicitTimezone: "value = NCName", one of required, prohibited, optional.
A facet other than pattern, enumeration and assertion given twice in one step is an error. -/
def mapFacets (X : XmlEnv) (S : Schema) (B : STD) (xs : List XFacet) : Except MapError (List Facet) :=
  let kinds : List FacetKind := [.length, .minLength, .maxLength, .pattern, .enumeration, .whiteSpace,
    .maxInclusive, .maxExclusive, .minExclusive, .minInclusive, .totalDigits, .fractionDigits,
    .assertions, .explicitTimezone]
  kinds.foldlM (init := []) fun acc k =>
    let es := xs.filter (·.kind == k)
    if es.isEmpty then .ok acc else
    match k with
    | .pattern =>
      let R := joinBranches (es.map (·.value.toList))
      match patternValueErrors X.env.unicode X.unknownBlocksAreErrors R with
      | [] => .ok (acc ++ [.pattern [String.ofList R]])
      | m :: _ => .error (.error m)
    | .enumeration =>
      match es.mapM (fun e => validateLiteral X.env S B e.value.toList) with
      | some vs => .ok (acc ++ [.enumeration vs])
      | none => .error (.error "Enumeration value")
    | .assertions => .ok (acc ++ [.assertions (es.map (·.value))])
    | _ =>
      match es with
      | [e] => do
        let fx ← mapFixed X e.fixed
        let bound (mk : AtomicValue → Bool → Facet) : Except MapError (List Facet) :=
          match (validateLiteral X.env S B e.value.toList).bind SimpleValue.asAtom with
          | some v => .ok (acc ++ [mk v fx])
          | none => .error (.error "bound not in the value space of the base type")
        match k with
        | .length => do let n ← mapNat X "nonNegativeInteger" e.value; pure (acc ++ [.length n fx])
        | .minLength => do let n ← mapNat X "nonNegativeInteger" e.value; pure (acc ++ [.minLength n fx])
        | .maxLength => do let n ← mapNat X "nonNegativeInteger" e.value; pure (acc ++ [.maxLength n fx])
        | .totalDigits => do let n ← mapNat X "positiveInteger" e.value; pure (acc ++ [.totalDigits n fx])
        | .fractionDigits => do let n ← mapNat X "nonNegativeInteger" e.value; pure (acc ++ [.fractionDigits n fx])
        | .whiteSpace =>
          match (wsCollapse e.value.toList) with
          | ['p','r','e','s','e','r','v','e'] => .ok (acc ++ [.whiteSpace .preserve fx])
          | ['r','e','p','l','a','c','e'] => .ok (acc ++ [.whiteSpace .replace fx])
          | ['c','o','l','l','a','p','s','e'] => .ok (acc ++ [.whiteSpace .collapse fx])
          | _ => .error (.error "whiteSpace value")
        | .explicitTimezone =>
          match (wsCollapse e.value.toList) with
          | ['r','e','q','u','i','r','e','d'] => .ok (acc ++ [.explicitTimezone .required fx])
          | ['p','r','o','h','i','b','i','t','e','d'] => .ok (acc ++ [.explicitTimezone .prohibited fx])
          | ['o','p','t','i','o','n','a','l'] => .ok (acc ++ [.explicitTimezone .optional fx])
          | _ => .error (.error "explicitTimezone value")
        | .maxInclusive => bound .maxInclusive
        | .maxExclusive => bound .maxExclusive
        | .minExclusive => bound .minExclusive
        | .minInclusive => bound .minInclusive
        | _ => .ok acc
      | _ => .error (.error "facet specified more than once in one step")

/-- One `<restriction>` step on `B` (4.1.2 {facets} case 1, {variety} "the {variety} of the {base
type definition}", the list / union properties case 2 "the {item type definition} / {member type
definitions} of the {base type definition}"); every constraint of 4.1.5 and 4.3 is checked, and
4.3.1.4 clauses 1.2 / 2.2 against the schema. -/
def restrictionStep (X : XmlEnv) (S : Schema) (B : STD) (nm : String) (final : Option String)
    (facets : List XFacet) : Except MapError STD := do
  let step ← mapFacets X S B facets
  let (T, errs) := restrictSTD B nm step
  let T := { T with final := finalOf (final.getD X.finalDefault).toList, targetNamespace := X.targetNamespace }
  let errs := errs ++ lengthHistoryErrors (S ++ [T]) T
  match errs with
  | [] => pure T
  | m :: _ => throw (.error m)

/-- 4.1.2 the property mapping of a `<simpleType>` element: returns the anonymous definitions it
contains and its own definition. `nm` is the name to use if the element has no `name` attribute.
4.1.3 Schema Representation Constraints: "Either the itemType [attribute] or the <simpleType>
[child] of the <list> element must be present, but not both"; "Either the base [attribute] or the
simpleType [child] of the <restriction> element must be present, but not both"; "Either the
memberTypes [attribute] of the <union> element must be non-empty or there must be at least one
simpleType [child]". Fuel bounds the nesting of anonymous definitions. -/
def mapSimpleType (X : XmlEnv) : Nat → Schema → String → XSimpleType → Except MapError (List STD × STD)
  | 0, _, _, _ => .error (.error "nesting too deep")
  | f + 1, S, nm, .restriction name final base inline facets =>
    let nm := name.getD nm
    match base, inline with
    | some b, none => do
      let B ← resolve S b
      let T ← restrictionStep X S B nm final facets
      pure ([], T)
    | none, some x => do
      let (ds, B) ← mapSimpleType X f S (nm ++ "#base") x
      let S' := S ++ ds ++ [B]
      let T ← restrictionStep X S' B nm final facets
      pure (ds ++ [B], T)
    | _, _ => .error (.error "base attribute or simpleType child")
  | f + 1, S, nm, .list name final itemType inline =>
    let nm := name.getD nm
    let fin := finalOf (final.getD X.finalDefault).toList
    match itemType, inline with
    | some i, none => do
      let I ← resolve S i
      if I.final.contains .list then throw (.error "final of item type") else
      let L := listSTD nm i
      pure ([], { L with final := fin, targetNamespace := X.targetNamespace })
    | none, some x => do
      let (ds, I) ← mapSimpleType X f S (nm ++ "#item") x
      let L := listSTD nm I.name
      pure (ds ++ [I], { L with final := fin, targetNamespace := X.targetNamespace })
    | _, _ => .error (.error "itemType attribute or simpleType child")
  | f + 1, S, nm, .union name final memberTypes inline =>
    let nm := name.getD nm
    let fin := finalOf (final.getD X.finalDefault).toList
    let names := memberTypes.getD []
    if names.isEmpty && inline.isEmpty then .error (.error "memberTypes attribute or simpleType children") else
    do
      let ms ← names.mapM (resolve S)
      if ms.any (·.final.contains .union) then throw (.error "final of member type") else
      let inl ← ((List.range inline.length).zip inline).mapM fun (i, x) =>
        mapSimpleType X f S (nm ++ "#m" ++ toString i) x
      let ds := inl.flatMap fun (d, I) => d ++ [I]
      let U := unionSTD nm (names ++ inl.map (fun p => p.2.name))
      pure (ds, { U with final := fin, targetNamespace := X.targetNamespace })

/-- Map the top-level `<simpleType>` elements of a schema document, in rounds: a definition that
refers to one not yet mapped waits for a later round; if a round makes no progress the references
are unresolved or circular. -/
def mapRounds (X : XmlEnv) : Nat → Schema → List XSimpleType → Except MapError Schema
  | 0, S, [] => .ok S
  | 0, _, _ => .error (.error "unresolved or circular references")
  | f + 1, S, pending =>
    if pending.isEmpty then .ok S else
    let results := pending.map fun x => (x, mapSimpleType X 16 S (x.name.getD "#top") x)
    match results.find? (fun r => match r.2 with | .error (.error _) => true | _ => false) with
    | some (_, .error e) => .error e
    | _ =>
      let done := results.filterMap fun r => match r.2 with | .ok v => some v | _ => none
      let waiting := results.filterMap fun r => match r.2 with | .error (.unresolved _) => some r.1 | _ => none
      if done.isEmpty then .error (.error "unresolved or circular references") else
      mapRounds X f (S ++ done.flatMap fun (ds, T) => ds ++ [T]) waiting

/-- The schema defined by a list of top-level `<simpleType>` elements together with the built-ins
(4.1.6 "present by definition in every schema"); every top-level element must have a name, and
the component constraints (4.1.1, 2.4.1.3) must hold for the new definitions. -/
def mapSchema (X : XmlEnv) (xs : List XSimpleType) : Except MapError Schema := do
  if xs.any (·.name.isNone) then throw (.error "top-level simpleType without name")
  let S ← mapRounds X (xs.length + 1) builtinSchema xs
  -- the built-ins satisfy the constraints (`builtin_component_constraints`); check the new ones
  if !S.namesUnique then throw (.error "names not unique")
  match S.componentErrorsFor (S.drop builtinSchema.length) with
  | [] => pure S
  | (n, m) :: _ => throw (.error (n ++ ": " ++ m))

/-- Whether the mapping succeeded. -/
def mapsOK (X : XmlEnv) (xs : List XSimpleType) : Bool :=
  match mapSchema X xs with | .ok _ => true | .error _ => false

/-- Validate a literal against a named definition of the schema mapped from `xs` (after the
whiteSpace facet, refusing NOTATION without enumeration, 3.3.19). -/
def xmlValidate (X : XmlEnv) (xs : List XSimpleType) (n : String) (L : String) : Option SimpleValue :=
  match mapSchema X xs with
  | .ok S => match S.lookup n with
    | some T => validateLiteralChecked X.env S T L.toList
    | none => none
  | .error _ => none

/-- Whether a literal is valid for a named definition of the mapped schema. -/
def xmlValid (X : XmlEnv) (xs : List XSimpleType) (n : String) (L : String) : Bool :=
  (xmlValidate X xs n L).isSome

end Owl2Verify.SemWeb.Full.XsdDatatypes
