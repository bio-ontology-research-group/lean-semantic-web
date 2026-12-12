import Owl2Verify.SemWeb.Full.OwlXml.Schema

/-!
# Schema validation and the prose constraints of Section 3

Part 4 of `Owl2Verify.SemWeb.Full.OwlXml`.  An executable validator for the schema of
Section 3.4 (`validateDoc` returns the list of errors, empty iff the tree is valid) and the
three constraints of Sections 3.1 and 4 that are stated in prose:

* exactly one of the attributes `IRI` / `abbreviatedIRI` on each element (Section 3.1, "This
  constraint is not expressed in the Schema for technical reasons"),
* every prefix used in an `abbreviatedIRI` is declared by a `Prefix` element (Section 3.1),
* prefix names are unique per file ("a prefix may be defined by only one Prefix element"); this
  one IS in the schema as `xsd:unique name="prefix"`.

What the validator checks of XSD: element declaration of the root; for each element the
attributes (declared, required, simple type of the value, the four `xml:` special attributes
where allowed, `xsi:` attributes ignored), the content (element-only: no non-blank text, child
element names accepted by the content model; simple content: no child elements, text valid for
the simple type), the `xsd:unique` constraint, and the uniqueness of `xml:id` values (`xs:ID`,
added in the completion pass of December 2026).  Not modelled: `xsi:type`, `xsi:nil`, element
declarations outside the schema's namespace.
-/

namespace Owl2Verify.SemWeb.Full.OwlXml

/-- `xsd:nonNegativeInteger` lexical value: optional sign, digits; a `-` sign is allowed only
for zero (XSD 1.1 Part 2, 3.4.20: lexical space of `integer` restricted to values >= 0). -/
def parseNonNeg (s : String) : Option Nat :=
  let l := (collapse s).toList
  let (neg, ds) := match l with
    | '+' :: r => (false, r)
    | '-' :: r => (true, r)
    | r => (false, r)
  if ds.isEmpty || !ds.all Char.isDigit then none
  else
    let v := ds.foldl (fun a d => 10 * a + (d.toNat - 48)) 0
    if neg && v != 0 then none else some v

/-- Is a string a valid lexical value of the simple type? (`whiteSpace`: `anyURI`, `NCName` and
`nonNegativeInteger` collapse; `abbreviatedIRI` and `prefixName` are restrictions of `xsd:string`
and preserve whitespace.) -/
def SType.valid (P : Params) : SType → String → Bool
  | .anyURI, s => P.isAnyURI (collapse s)
  | .abbreviatedIRI, s => PrefixedName.test s
  | .NCName, s => ncName.test (collapse s)
  | .nonNegativeInteger, s => (parseNonNeg s).isSome
  | .prefixName, s => prefixNamePattern.test s
  | .string, _ => true

/-- The type of the four attributes of `xml:specialAttrs` (xml.xsd): `xml:base` is `anyURI`,
`xml:lang` a language or the empty string, `xml:space` an enumeration, `xml:id` an `ID`
(here: an `NCName`). -/
def xmlAttrValid (P : Params) (l : String) (v : String) : Bool :=
  match l with
  | "base" => P.isAnyURI (collapse v)
  | "lang" => v == "" || xsLanguage.test v
  | "space" => collapse v == "default" || collapse v == "preserve"
  | "id" => ncName.test (collapse v)
  | _ => false

def err1 (k d : String) : List Err := [⟨k, d⟩]

/-- Errors in the attributes of an element of the given type. -/
def checkAttrs (P : Params) (t : CType) (n : XNode) : List Err :=
  match n with
  | .text _ => []
  | .elem q attrs _ =>
    let decls := effAttrs schemaTypes 8 t
    let sp := effSpecial schemaTypes 8 t
    let perAttr := attrs.flatMap fun (a, v) =>
      if a.ns == "" then
        match decls.find? (fun d => d.name == a.loc) with
        | none => err1 "unexpected-attribute" (q.loc ++ "/@" ++ a.loc)
        | some d => if d.type.valid P v then [] else err1 "invalid-attribute-value" (q.loc ++ "/@" ++ a.loc)
      else if a.ns == xmlNs then
        if sp && xmlAttrValid P a.loc v then [] else err1 "invalid-xml-attribute" (q.loc ++ "/@xml:" ++ a.loc)
      else if a.ns == xsiNs then []
      else err1 "foreign-attribute" (q.loc ++ "/@" ++ a.ns ++ a.loc)
    let missing := (decls.filter (·.required)).flatMap fun d =>
      match lookupAttr attrs (attrName d.name) with
      | none => err1 "missing-attribute" (q.loc ++ "/@" ++ d.name)
      | some _ => []
    perAttr ++ missing

/-- Simple type of a type's content, looking through the derivation chain. -/
def effSimple (ts : List CType) : Nat → CType → Option SType
  | 0, t => t.simpleBase
  | f + 1, t =>
      match t.simpleBase with
      | some s => some s
      | none =>
          match t.base with
          | none => none
          | some b => match findTypeIn ts b with
              | none => none
              | some bt => effSimple ts f bt

/-- Child element nodes. -/
def XNode.elemKids (n : XNode) : List XNode := n.children.filter (fun
  | .elem _ _ _ => true
  | .text _ => false)

/-- Name of an element node (empty for text). -/
def XNode.qname : XNode → QName
  | .elem q _ _ => q
  | .text _ => ⟨"", ""⟩

/-- Errors in the content of an element of the given type. -/
def checkContent (P : Params) (t : CType) (n : XNode) : List Err :=
  let ks := n.elemKids
  match effSimple schemaTypes 8 t with
  | some s =>
      (if ks.isEmpty then [] else err1 "element-in-simple-content" n.qname.loc) ++
      (if s.valid P n.textContent then [] else err1 "invalid-content" n.qname.loc)
  | none =>
      let txt := if n.children.all (fun k => match k with | .text s => isBlank s | _ => true) then []
                 else err1 "text-in-element-only-content" n.qname.loc
      let wrongNs := ks.flatMap fun k =>
        if k.qname.ns == owlNs then [] else err1 "foreign-element" k.qname.loc
      let model := (effPart schemaTypes 8 t).accepts (ks.map (·.qname.loc))
      txt ++ wrongNs ++ (if model then [] else err1 "content-model" n.qname.loc)

/-- The part of a string after its last occurrence of a character (the whole string if none). -/
def afterLast (c : Char) (s : String) : String :=
  String.ofList ((s.toList.reverse.takeWhile (· != c)).reverse)

/-- The `xsd:unique` constraints of an element: the selected children have distinct field
values.  (The only constraint of the schema: `Prefix`/`@name` below `Ontology`.) -/
def checkUnique (n : XNode) : List Err :=
  (schemaUniques.filter (fun u => u.1 == n.qname.loc)).flatMap fun (_, sel, fld) =>
    let selName := afterLast ':' sel
    let fieldName := afterLast '@' fld
    let vals := (n.elemKids.filter (fun k => k.qname.loc == selName)).filterMap
      (fun k => match k with
        | .elem _ attrs _ => lookupAttr attrs (attrName fieldName)
        | _ => none)
    if vals.eraseDups.length == vals.length then [] else err1 "unique-violation" (n.qname.loc ++ "/" ++ selName)

/-- Validate an element against its declared complex type (fuel = depth bound). -/
def validateElem (P : Params) : Nat → CType → XNode → List Err
  | 0, _, _ => err1 "fuel" ""
  | f + 1, t, n =>
      checkAttrs P t n ++ checkContent P t n ++ checkUnique n ++
      n.elemKids.flatMap fun k =>
        match elemTypeName k.qname.loc with
        | none => []
        | some tn =>
            match findType tn with
            | none => []
            | some ct => validateElem P f ct k

/-- The values of all `xml:id` attributes in a tree, in document order, after whitespace
collapsing (the type `xs:ID` of `xml:id` in xml.xsd is a restriction of `NCName`, which
collapses).  Fuel = depth bound. -/
def xmlIdsAux : Nat → XNode → List String
  | 0, _ => []
  | _ + 1, .text _ => []
  | f + 1, .elem _ attrs ks =>
      (match lookupAttr attrs (xmlAttr "id") with
       | some v => [collapse v]
       | none => []) ++
      ks.toList.flatMap (xmlIdsAux f)

/-- `xs:ID` uniqueness (XSD 1.1 Part 1, "Validation Rule: Validation Root Valid (ID/IDREF
Table)": no ID value may be bound to two elements).  The schema's only `xs:ID` is `xml:id` of
`xml:specialAttrs` (imported from xml.xsd); the schema has no `xs:IDREF`, so the IDREF half of
the rule is vacuous.  (Completion pass, December 2026.) -/
def xmlIdErrors (root : XNode) : List Err :=
  let ids := xmlIdsAux (root.size + 1) root
  if ids.eraseDups.length == ids.length then [] else err1 "duplicate-xml-id" ""

/-- Validation of a document root: the root must be a GLOBAL element declaration; then the
element tree is validated and the ID table is checked (`xmlIdErrors`). -/
def validateDoc (P : Params) (root : XNode) : List Err :=
  match root with
  | .text _ => err1 "root-is-text" ""
  | .elem q _ _ =>
      if q.ns != owlNs then err1 "root-namespace" q.loc
      else match schemaElements.find? (fun e => e.name == q.loc && e.global) with
        | none => err1 "root-not-declared" q.loc
        | some e =>
            match findType e.type with
            | none => err1 "undefined-type" e.type
            | some ct => validateElem P (root.size + 1) ct root ++ xmlIdErrors root

/-- The tree is valid against the schema of Section 3.4. -/
def SchemaValid (P : Params) (root : XNode) : Prop := validateDoc P root = []

instance (P : Params) (root : XNode) : Decidable (SchemaValid P root) :=
  inferInstanceAs (Decidable (validateDoc P root = []))

/-! ## The prose constraints of Section 3.1 -/

/-- Names of the prefixes declared by the `Prefix` children of the root. -/
def declaredPrefixes (root : XNode) : List String :=
  (root.elemKids.filter (fun k => k.qname.loc == "Prefix")).filterMap
    (fun k => match k with | .elem _ attrs _ => lookupAttr attrs (attrName "name") | _ => none)

/-- The prefix name of an abbreviated IRI `pn:rp` (without the colon): everything before the
first `:`. -/
def prefixOf (s : String) : String := String.ofList (s.toList.takeWhile (· != ':'))

/-- "On any element, one, and exactly one, of an IRI attribute or an abbreviatedIRI attribute
MUST appear."  Applied to every element whose type declares the attribute `abbreviatedIRI`
(the elements for which the sentence is meaningful, see the Observations). -/
def iriAttrErrors (P : Params) : Nat → CType → XNode → List Err
  | 0, _, _ => []
  | f + 1, t, n =>
      let here :=
        match n with
        | .elem q attrs _ =>
            if (effAttrs schemaTypes 8 t).any (·.name == "abbreviatedIRI") then
              let c := (if (lookupAttr attrs (attrName "IRI")).isSome then 1 else 0) +
                       (if (lookupAttr attrs (attrName "abbreviatedIRI")).isSome then 1 else 0)
              if c == 1 then [] else err1 "iri-attribute-count" q.loc
            else []
        | .text _ => []
      here ++ n.elemKids.flatMap fun k =>
        match elemTypeName k.qname.loc with
        | none => []
        | some tn => match findType tn with
            | none => []
            | some ct => iriAttrErrors P f ct k

/-- "Such ontology documents MUST declare all prefixes used in the values of abbreviatedIRI
attributes using a Prefix element in that document" (we also check the text of `AbbreviatedIRI`
elements, which the sentence does not mention but the schema allows). -/
def prefixUseErrors (declared : List String) : Nat → XNode → List Err
  | 0, _ => []
  | f + 1, n =>
      let here :=
        match n with
        | .elem q attrs _ =>
            (match lookupAttr attrs (attrName "abbreviatedIRI") with
             | some a => if declared.contains (prefixOf a) then [] else err1 "undeclared-prefix" a
             | none => []) ++
            (if q.loc == "AbbreviatedIRI" then
               (let a := n.textContent
                if declared.contains (prefixOf a) then [] else err1 "undeclared-prefix" a)
             else [])
        | .text _ => []
      here ++ n.elemKids.flatMap (prefixUseErrors declared f)

/-- All prose constraints of Section 3.1 hold for a document. -/
def proseErrors (P : Params) (root : XNode) : List Err :=
  (match findType "Ontology" with
   | some ct => iriAttrErrors P (root.size + 1) ct root
   | none => err1 "undefined-type" "Ontology") ++
  prefixUseErrors (declaredPrefixes root) (root.size + 1) root

/-- Section 3.1 prose constraints. -/
def ProseOk (P : Params) (root : XNode) : Prop := proseErrors P root = []

instance (P : Params) (root : XNode) : Decidable (ProseOk P root) :=
  inferInstanceAs (Decidable (proseErrors P root = []))

end Owl2Verify.SemWeb.Full.OwlXml
