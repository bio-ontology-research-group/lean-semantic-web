import Owl2Verify.SemWeb.Full.SparqlResults.Core

/-!
  Owl2Verify.SemWeb.Full.SparqlResults.Xml

  SPARQL Query Results XML Format (Second Edition), W3C Recommendation 21 March 2013.

  Modelling: a namespace-aware XML element tree (`XNode`) is the "abstract document".  Parsing
  XML characters into the tree and printing it back (entity escaping, `<?xml?>` declaration,
  encodings, namespace prefixes) is a PARAMETER (`XmlCodec`).  The serialiser `toXml` and
  reader `fromXml` are fully executable; `xmlValid` is the normative RELAX NG schema
  (result.rnc) / W3C XML Schema (result.xsd), with the XSD datatypes `xs:NMTOKEN` and
  `xs:anyURI` as parameters (`XsdLex`).
-/

namespace Owl2Verify.SemWeb.Full.SparqlResults

/-- Expanded name: namespace URI ("" for no namespace) and local name. -/
structure QName where
  ns : String
  ln : String
  deriving DecidableEq, Repr

/-- Namespace-aware XML infoset fragment: text nodes and elements with attributes. -/
inductive XNode where
  | text (s : String)
  | elem (name : QName) (attrs : List (QName × String)) (kids : List XNode)
  deriving Repr

/-- 2.1: "the http://www.w3.org/2005/sparql-results# namespace". -/
def sparqlNs : String := "http://www.w3.org/2005/sparql-results#"
/-- The `xml:` namespace (for `xml:lang`). -/
def xmlNs : String := "http://www.w3.org/XML/1998/namespace"
/-- The XML Schema instance namespace (for `xsi:schemaLocation`, section 4). -/
def xsiNs : String := "http://www.w3.org/2001/XMLSchema-instance"
/-- The `targetNamespace` / `res:` namespace declared in the normative schemas result.xsd,
result.rnc, result.rng (section 4).  NOTE: differs from `sparqlNs`; see `schemaNs_ne_documentNs`. -/
def schemaTargetNs : String := "http://www.w3.org/2007/SPARQL/results#"

/-- Element name in the results namespace. -/
def sr (ln : String) : QName := ⟨sparqlNs, ln⟩
def nameAttr : QName := ⟨"", "name"⟩
def hrefAttr : QName := ⟨"", "href"⟩
def datatypeAttr : QName := ⟨"", "datatype"⟩
def indexAttr : QName := ⟨"", "index"⟩
def langAttr : QName := ⟨xmlNs, "lang"⟩

/-- Attribute lookup. -/
def getAttr : List (QName × String) → QName → Option String
  | [], _ => none
  | (q, s) :: r, n => if q = n then some s else getAttr r n

/-! ## Serialiser (sections 2.1, 2.2, 2.3.1, 2.3.2) -/

/-- Text content of an element (an empty string gives no text node). -/
def textKids (s : String) : List XNode := if s = "" then [] else [XNode.text s]

/-- 2.3.1, the five term encodings:
`<uri>U</uri>`, `<literal>S</literal>`, `<literal xml:lang="L">S</literal>`,
`<literal datatype="D">S</literal>`, `<bnode>I</bnode>`. -/
def termToXml : Term → XNode
  | .iri i => .elem (sr "uri") [] (textKids i)
  | .bnode b => .elem (sr "bnode") [] (textKids b)
  | .lit s .plain => .elem (sr "literal") [] (textKids s)
  | .lit s (.lang l) => .elem (sr "literal") [(langAttr, l)] (textKids s)
  | .lit s (.typed d) => .elem (sr "literal") [(datatypeAttr, d)] (textKids s)

/-- 2.3.1: "<binding name="x"> ... </binding>". -/
def bindingToXml (p : String × Term) : XNode :=
  .elem (sr "binding") [(nameAttr, p.1)] [termToXml p.2]

/-- 2.3.1: one `result` element per solution; unbound variables get no `binding`. -/
def resultToXml (μ : Solution) : XNode := .elem (sr "result") [] (μ.map bindingToXml)

def variableToXml (v : String) : XNode := .elem (sr "variable") [(nameAttr, v)] []
def linkToXml (l : String) : XNode := .elem (sr "link") [(hrefAttr, l)] []

/-- 2.2: head = `variable` elements (in order), then `link` elements. -/
def headToXml (h : Header) : XNode :=
  .elem (sr "head") [] (h.vars.map variableToXml ++ h.links.map linkToXml)

/-- 2.3.2: `<boolean>true</boolean>` / `<boolean>false</boolean>`. -/
def booleanToXml (b : Bool) : XNode :=
  .elem (sr "boolean") [] [XNode.text (if b then "true" else "false")]

/-- 2.1: `sparql` element with `head` then `results` or `boolean`. -/
def toXml (d : SrDoc) : XNode :=
  .elem (sr "sparql") []
    [headToXml d.head,
     match d.body with
     | .bindings sols => .elem (sr "results") [] (sols.map resultToXml)
     | .boolean b => booleanToXml b]

/-! ## Reader -/

def isWsChar (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- XML whitespace collapse at the ends (as for `xs:boolean`). -/
def trimWs (s : String) : String :=
  String.ofList (((s.toList.dropWhile isWsChar).reverse.dropWhile isWsChar).reverse)

/-- `xs:boolean` lexical space: true, false, 1, 0 (after whitespace collapse). -/
def parseXsBoolean (s : String) : Option Bool :=
  let t := trimWs s
  if t = "true" ∨ t = "1" then some true
  else if t = "false" ∨ t = "0" then some false
  else none

def XNode.isElem : XNode → Bool
  | .elem .. => true
  | .text _ => false

/-- Children of an element-only content: whitespace-only text is ignorable, other text is
an error. -/
def elemKids : List XNode → Option (List XNode)
  | [] => some []
  | .text s :: r => if s.toList.all isWsChar then elemKids r else none
  | .elem q a k :: r => match elemKids r with
    | none => none
    | some rs => some (.elem q a k :: rs)

/-- Content of a text-only element (`xs:string` / mixed): concatenation of its text children;
element children are an error. -/
def textContent : List XNode → Option String
  | [] => some ""
  | .text s :: r => match textContent r with
    | none => none
    | some t => some (s ++ t)
  | .elem .. :: _ => none

/-- Element with a given local name in the results namespace. -/
def asElem (n : String) : XNode → Option (List (QName × String) × List XNode)
  | .elem q a k => if q = sr n then some (a, k) else none
  | .text _ => none

/-- 2.3.1: decode an RDF term element. A `literal` carrying both `xml:lang` and `datatype`
is not an RDF 1.0 term and is rejected. -/
def termFromXml : XNode → Option Term
  | .text _ => none
  | .elem q a k =>
    if q = sr "uri" then
      match textContent k with
      | none => none
      | some s => some (.iri s)
    else if q = sr "bnode" then
      match textContent k with
      | none => none
      | some s => some (.bnode s)
    else if q = sr "literal" then
      match textContent k with
      | none => none
      | some s => match getAttr a langAttr, getAttr a datatypeAttr with
        | none, none => some (.lit s .plain)
        | some l, none => some (.lit s (.lang l))
        | none, some d => some (.lit s (.typed d))
        | some _, some _ => none
    else none

def bindingFromXml (x : XNode) : Option (String × Term) :=
  match asElem "binding" x with
  | none => none
  | some (a, k) => match getAttr a nameAttr, elemKids k with
    | some n, some [t] => match termFromXml t with
      | none => none
      | some tm => some (n, tm)
    | _, _ => none

def resultFromXml (x : XNode) : Option Solution :=
  match asElem "result" x with
  | none => none
  | some (_, k) => match elemKids k with
    | none => none
    | some bs => mapOpt bindingFromXml bs

def varNameFromXml : XNode → Option String
  | .text _ => none
  | x@(.elem _ _ _) => match asElem "variable" x with
    | none => none
    | some (a, k) => match elemKids k with
      | some [] => getAttr a nameAttr
      | _ => none

def linkFromXml (x : XNode) : Option String :=
  match asElem "link" x with
  | none => none
  | some (a, k) => match elemKids k with
    | some [] => getAttr a hrefAttr
    | _ => none

/-- Leading `variable` elements, and the remainder. -/
def readVars : List XNode → List String × List XNode
  | [] => ([], [])
  | x :: r => match varNameFromXml x with
    | some v => match readVars r with
      | (vs, rest) => (v :: vs, rest)
    | none => ([], x :: r)

def headFromXml (x : XNode) : Option Header :=
  match asElem "head" x with
  | none => none
  | some (_, k) => match elemKids k with
    | none => none
    | some kids => match readVars kids with
      | (vs, rest) => match mapOpt linkFromXml rest with
        | none => none
        | some ls => some ⟨vs, ls⟩

/-- Reader for a SPARQL Results Document tree.  Requires: root `sparql` with exactly a `head`
and a `results` or `boolean` element, in that order; for `boolean`, no `variable` in the head
(2.2). -/
def fromXml (x : XNode) : Option SrDoc :=
  match asElem "sparql" x with
  | none => none
  | some (_, k) => match elemKids k with
    | some [h, b] => match headFromXml h with
      | none => none
      | some hd => match asElem "results" b with
        | some (_, rk) => match elemKids rk with
          | none => none
          | some rs => match mapOpt resultFromXml rs with
            | none => none
            | some sols => some ⟨hd, .bindings sols⟩
        | none => match asElem "boolean" b with
          | some (_, bk) => match textContent bk with
            | none => none
            | some s => match parseXsBoolean s with
              | none => none
              | some v => if hd.vars = [] then some ⟨hd, .boolean v⟩ else none
          | none => none
    | _ => none

/-! ## XML character-level parsing and printing: a parameter -/

/-- Parameter (section 2: "an XML document"; the XML 1.0 syntax is another specification).
A codec between XML text and the element tree, with the single law the results format needs:
printing then parsing returns the tree (for trees that occur in results documents). -/
structure XmlCodec where
  print : XNode → String
  parse : String → Option XNode
  parse_print : ∀ x, parse (print x) = some x

/-! ## XML Schema (section 4) -/

/-- Parameters: the XSD datatypes `xs:NMTOKEN` (needs the XML 1.0 NameChar tables) and
`xs:anyURI` (any string for XSD 1.0 processors, but kept abstract). -/
structure XsdLex where
  nmtoken : String → Bool
  anyURI : String → Bool

def isText : XNode → Bool
  | .text _ => true
  | _ => false

/-- `xs:positiveInteger` lexical space (an optional `+`, digits, value > 0, whitespace
collapsed). -/
def isPositiveInteger (s : String) : Bool :=
  let cs := (trimWs s).toList
  let ds := match cs with | '+' :: r => r | _ => cs
  !ds.isEmpty && ds.all Char.isDigit && ds.any (· != '0')

/-- Attribute declarations: (name, required?, datatype check); `xsi:*` attributes are always
allowed (result.rnc `xsiSchemaLoc?`). -/
def allowedAttrs (spec : List (QName × Bool × (String → Bool))) (a : List (QName × String)) :
    Bool :=
  a.all (fun p => p.1.ns == xsiNs || spec.any (fun s => s.1 == p.1 && s.2.2 p.2)) &&
  spec.all (fun s => !s.2.1 || a.any (fun p => p.1 == s.1))

/-- Schema `term` choice: `uri | bnode | literal` (result.rnc). -/
def vTerm (ns : String) (lx : XsdLex) : XNode → Bool
  | .text _ => false
  | .elem q a k =>
    (q == ⟨ns, "uri"⟩ && allowedAttrs [] a && k.all isText) ||
    (q == ⟨ns, "bnode"⟩ && allowedAttrs [] a && k.all isText) ||
    (q == ⟨ns, "literal"⟩ &&
      allowedAttrs [(datatypeAttr, false, lx.anyURI), (langAttr, false, fun _ => true)] a &&
      k.all isText)

/-- `binding = element binding { nameAttr, (uri | bnode | literal) }`. -/
def vBinding (ns : String) (lx : XsdLex) : XNode → Bool
  | .text _ => false
  | .elem q a k =>
    q == ⟨ns, "binding"⟩ && allowedAttrs [(nameAttr, true, lx.nmtoken)] a &&
    (match elemKids k with
     | some [t] => vTerm ns lx t
     | _ => false)

/-- `result = element result { indexAttr?, binding* }`. -/
def vResult (ns : String) (lx : XsdLex) : XNode → Bool
  | .text _ => false
  | .elem q a k =>
    q == ⟨ns, "result"⟩ && allowedAttrs [(indexAttr, false, isPositiveInteger)] a &&
    (match elemKids k with
     | some bs => bs.all (vBinding ns lx)
     | none => false)

/-- `results = element results { result* }`. -/
def vResults (ns : String) (lx : XsdLex) : XNode → Bool
  | .text _ => false
  | .elem q a k =>
    q == ⟨ns, "results"⟩ && allowedAttrs [] a &&
    (match elemKids k with
     | some rs => rs.all (vResult ns lx)
     | none => false)

/-- `boolean = element boolean { xsd:boolean }`. -/
def vBoolean (ns : String) : XNode → Bool
  | .text _ => false
  | .elem q a k =>
    q == ⟨ns, "boolean"⟩ && allowedAttrs [] a &&
    (match textContent k with
     | some s => (parseXsBoolean s).isSome
     | none => false)

/-- `varName = element variable { nameAttr }` (empty content). -/
def vVariable (ns : String) (lx : XsdLex) : XNode → Bool
  | .text _ => false
  | .elem q a k =>
    q == ⟨ns, "variable"⟩ && allowedAttrs [(nameAttr, true, lx.nmtoken)] a &&
    (match elemKids k with
     | some [] => true
     | _ => false)

/-- `link = element link { hrefAttr }` (empty content). -/
def vLink (ns : String) (lx : XsdLex) : XNode → Bool
  | .text _ => false
  | .elem q a k =>
    q == ⟨ns, "link"⟩ && allowedAttrs [(hrefAttr, true, lx.anyURI)] a &&
    (match elemKids k with
     | some [] => true
     | _ => false)

def isNamed (ns ln : String) : XNode → Bool
  | .text _ => false
  | .elem q _ _ => q == ⟨ns, ln⟩

/-- `head = element head { varName*, link* }`. -/
def vHead (ns : String) (lx : XsdLex) : XNode → Bool
  | .text _ => false
  | .elem q a k =>
    q == ⟨ns, "head"⟩ && allowedAttrs [] a &&
    (match elemKids k with
     | some ks =>
         (ks.takeWhile (isNamed ns "variable")).all (vVariable ns lx) &&
         (ks.dropWhile (isNamed ns "variable")).all (vLink ns lx)
     | none => false)

/-- `sparql = element sparql { xsiSchemaLoc?, head, (results | boolean) }`; the schema is
parametrised by the namespace its element declarations use (`sparqlNs` per the prose of
section 2.1, `schemaTargetNs` per the files of section 4). -/
def xmlValid (ns : String) (lx : XsdLex) : XNode → Bool
  | .text _ => false
  | .elem q a k =>
    q == ⟨ns, "sparql"⟩ && allowedAttrs [] a &&
    (match elemKids k with
     | some [h, b] => vHead ns lx h && (vResults ns lx b || vBoolean ns b)
     | _ => false)

/-- The prose of 2.1 and the normative schema files of section 4 disagree on the namespace. -/
theorem schemaNs_ne_documentNs : schemaTargetNs ≠ sparqlNs := by decide


/-! ## Round trip -/

@[simp] theorem sr_inj (a b : String) : sr a = sr b ↔ a = b := by
  simp [sr]

theorem getAttr_lang (l : String) : getAttr [(langAttr, l)] langAttr = some l := by
  simp [getAttr]
theorem getAttr_lang_dt (l : String) : getAttr [(langAttr, l)] datatypeAttr = none := by
  simp [getAttr, langAttr, datatypeAttr]
theorem getAttr_dt (l : String) : getAttr [(datatypeAttr, l)] datatypeAttr = some l := by
  simp [getAttr]
theorem getAttr_dt_lang (l : String) : getAttr [(datatypeAttr, l)] langAttr = none := by
  simp [getAttr, langAttr, datatypeAttr]
theorem getAttr_name (l : String) : getAttr [(nameAttr, l)] nameAttr = some l := by
  simp [getAttr]
theorem getAttr_href (l : String) : getAttr [(hrefAttr, l)] hrefAttr = some l := by
  simp [getAttr]

theorem textContent_textKids (s : String) : textContent (textKids s) = some s := by
  unfold textKids
  split <;> simp_all [textContent]

theorem elemKids_of_all (l : List XNode) (h : ∀ x ∈ l, x.isElem = true) :
    elemKids l = some l := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    cases x with
    | text s => have := h (XNode.text s) (by simp); simp [XNode.isElem] at this
    | elem q a k =>
      simp only [elemKids]
      rw [ih (fun y hy => h y (by simp [hy]))]

theorem parse_true : parseXsBoolean "true" = some true := by decide
theorem parse_false : parseXsBoolean "false" = some false := by decide

theorem termFromXml_termToXml (t : Term) : termFromXml (termToXml t) = some t := by
  cases t with
  | iri i => simp [termToXml, termFromXml, textContent_textKids]
  | bnode b => simp [termToXml, termFromXml, textContent_textKids]
  | lit s k =>
    cases k with
    | plain => simp [termToXml, termFromXml, textContent_textKids, getAttr]
    | lang l => simp [termToXml, termFromXml, textContent_textKids, getAttr_lang, getAttr_lang_dt]
    | typed d => simp [termToXml, termFromXml, textContent_textKids, getAttr_dt, getAttr_dt_lang]

theorem bindingFromXml_bindingToXml (p : String × Term) :
    bindingFromXml (bindingToXml p) = some p := by
  have h : elemKids [termToXml p.2] = some [termToXml p.2] := by
    apply elemKids_of_all
    intro x hx
    simp at hx; subst hx
    cases p.2 with
    | iri _ => rfl
    | bnode _ => rfl
    | lit s k => cases k <;> rfl
  simp [bindingToXml, bindingFromXml, asElem, getAttr_name, h, termFromXml_termToXml]

theorem resultFromXml_resultToXml (μ : Solution) :
    resultFromXml (resultToXml μ) = some μ := by
  have h : elemKids (μ.map bindingToXml) = some (μ.map bindingToXml) := by
    apply elemKids_of_all
    intro x hx
    simp at hx
    obtain ⟨p, w, _, rfl⟩ := hx
    rfl
  have h2 := mapOpt_map_id bindingFromXml bindingToXml μ
    (fun p _ => bindingFromXml_bindingToXml p)
  simp [resultToXml, resultFromXml, asElem, h, h2]

theorem readVars_headKids (vs ls : List String) :
    readVars (vs.map variableToXml ++ ls.map linkToXml) = (vs, ls.map linkToXml) := by
  induction vs with
  | nil =>
    cases ls with
    | nil => rfl
    | cons l r => simp [readVars, linkToXml, varNameFromXml, asElem]
  | cons v r ih =>
    have e : varNameFromXml (variableToXml v) = some v := by
      simp [variableToXml, varNameFromXml, asElem, elemKids, getAttr_name]
    simp only [List.map_cons, List.cons_append, readVars, e, ih]

theorem headFromXml_headToXml (h : Header) : headFromXml (headToXml h) = some h := by
  obtain ⟨vars, links⟩ := h
  have hk : elemKids (vars.map variableToXml ++ links.map linkToXml)
      = some (vars.map variableToXml ++ links.map linkToXml) := by
    apply elemKids_of_all
    intro x hx
    simp at hx
    rcases hx with ⟨v, _, rfl⟩ | ⟨l, _, rfl⟩ <;> rfl
  have hl := mapOpt_map_id linkFromXml linkToXml links
    (fun l _ => by simp [linkToXml, linkFromXml, asElem, elemKids, getAttr_href])
  simp [headToXml, headFromXml, asElem, hk, readVars_headKids, hl]

theorem fromXml_toXml (d : SrDoc) (hd : d.BooleanHeadOk) : fromXml (toXml d) = some d := by
  obtain ⟨hh, b⟩ := d
  cases b with
  | bindings sols =>
    have hk : elemKids (sols.map resultToXml) = some (sols.map resultToXml) := by
      apply elemKids_of_all
      intro x hx
      simp at hx
      obtain ⟨p, _, rfl⟩ := hx
      rfl
    have h2 := mapOpt_map_id resultFromXml resultToXml sols
      (fun p _ => resultFromXml_resultToXml p)
    have hr : elemKids [headToXml hh, XNode.elem (sr "results") [] (sols.map resultToXml)]
        = some [headToXml hh, XNode.elem (sr "results") [] (sols.map resultToXml)] :=
      elemKids_of_all _ (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> rfl)
    simp [toXml, fromXml, asElem, hr, headFromXml_headToXml, hk, h2]
  | boolean v =>
    have hv : hh.vars = [] := hd
    have hr : elemKids [headToXml hh, booleanToXml v]
        = some [headToXml hh, booleanToXml v] :=
      elemKids_of_all _ (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> rfl)
    cases v <;> simp [toXml, fromXml, asElem, hr, headFromXml_headToXml, hv]
    · simp [booleanToXml, textContent, parse_false]
    · simp [booleanToXml, textContent, parse_true]

/-- Text-level round trip, for any XML codec (the codec is the parameter of 2.1 "XML
document"): print the tree of a document, parse it, read it back. -/
theorem xml_text_roundtrip (C : XmlCodec) (d : SrDoc) (hd : d.BooleanHeadOk) :
    (C.parse (C.print (toXml d))).bind fromXml = some d := by
  rw [C.parse_print]
  exact fromXml_toXml d hd


/-! ## The serialiser produces schema-valid documents -/

/-- The lexical side conditions of the schema datatypes for a document: variable names are
`xs:NMTOKEN`s, links and datatype IRIs are `xs:anyURI`s. -/
def SrDoc.LexOk (lx : XsdLex) (d : SrDoc) : Prop :=
  (∀ v ∈ d.head.vars, lx.nmtoken v = true) ∧ (∀ l ∈ d.head.links, lx.anyURI l = true) ∧
  match d.body with
  | .bindings sols => ∀ μ ∈ sols, ∀ p ∈ μ, lx.nmtoken p.1 = true ∧
      ∀ s dt, p.2 = Term.lit s (.typed dt) → lx.anyURI dt = true
  | .boolean _ => True

theorem allowedAttrs_nil : allowedAttrs [] [] = true := rfl

theorem all_isText_textKids (s : String) : (textKids s).all isText = true := by
  unfold textKids; split <;> simp [isText]

theorem vTerm_termToXml (lx : XsdLex) (t : Term)
    (h : ∀ s dt, t = Term.lit s (.typed dt) → lx.anyURI dt = true) :
    vTerm sparqlNs lx (termToXml t) = true := by
  cases t with
  | iri i => simp [vTerm, termToXml, sr, allowedAttrs_nil, all_isText_textKids]
  | bnode b => simp [vTerm, termToXml, sr, allowedAttrs_nil, all_isText_textKids]
  | lit s k =>
    cases k with
    | plain => simp [vTerm, termToXml, sr, allowedAttrs, all_isText_textKids]
    | lang l =>
      simp [vTerm, termToXml, sr, allowedAttrs, langAttr, datatypeAttr, all_isText_textKids,
        xsiNs, xmlNs]
    | typed d =>
      have := h s d rfl
      simp [vTerm, termToXml, sr, allowedAttrs, langAttr, datatypeAttr, all_isText_textKids,
        xsiNs, xmlNs, this]

theorem elemKids_term (t : Term) : elemKids [termToXml t] = some [termToXml t] := by
  apply elemKids_of_all
  intro x hx
  simp at hx; subst hx
  cases t with
  | iri _ => rfl
  | bnode _ => rfl
  | lit s k => cases k <;> rfl

theorem vBinding_bindingToXml (lx : XsdLex) (p : String × Term) (hn : lx.nmtoken p.1 = true)
    (h : ∀ s dt, p.2 = Term.lit s (.typed dt) → lx.anyURI dt = true) :
    vBinding sparqlNs lx (bindingToXml p) = true := by
  simp [vBinding, bindingToXml, sr, allowedAttrs, nameAttr, xsiNs, hn, elemKids_term,
    vTerm_termToXml lx p.2 h]

theorem vResult_resultToXml (lx : XsdLex) (μ : Solution)
    (h : ∀ p ∈ μ, lx.nmtoken p.1 = true ∧
      ∀ s dt, p.2 = Term.lit s (.typed dt) → lx.anyURI dt = true) :
    vResult sparqlNs lx (resultToXml μ) = true := by
  have hk : elemKids (μ.map bindingToXml) = some (μ.map bindingToXml) := by
    apply elemKids_of_all
    intro x hx
    simp at hx
    obtain ⟨p, w, _, rfl⟩ := hx
    rfl
  simp only [vResult, resultToXml, hk]
  simp [sr, allowedAttrs]
  intro p w hm
  exact vBinding_bindingToXml lx (p, w) (h (p, w) hm).1 (h (p, w) hm).2

theorem takeWhile_headKids (vs ls : List String) :
    (vs.map variableToXml ++ ls.map linkToXml).takeWhile (isNamed sparqlNs "variable")
      = vs.map variableToXml := by
  induction vs with
  | nil =>
    cases ls with
    | nil => rfl
    | cons l r => simp [isNamed, linkToXml, sr]
  | cons v r ih =>
    simp [isNamed, variableToXml, sr, ih]

theorem dropWhile_headKids (vs ls : List String) :
    (vs.map variableToXml ++ ls.map linkToXml).dropWhile (isNamed sparqlNs "variable")
      = ls.map linkToXml := by
  induction vs with
  | nil =>
    cases ls with
    | nil => rfl
    | cons l r => simp [isNamed, linkToXml, sr]
  | cons v r ih =>
    simp [isNamed, variableToXml, sr, ih]

theorem vHead_headToXml (lx : XsdLex) (h : Header)
    (hv : ∀ v ∈ h.vars, lx.nmtoken v = true) (hl : ∀ l ∈ h.links, lx.anyURI l = true) :
    vHead sparqlNs lx (headToXml h) = true := by
  have hk : elemKids (h.vars.map variableToXml ++ h.links.map linkToXml)
      = some (h.vars.map variableToXml ++ h.links.map linkToXml) := by
    apply elemKids_of_all
    intro x hx
    simp at hx
    rcases hx with ⟨v, _, rfl⟩ | ⟨l, _, rfl⟩ <;> rfl
  simp only [vHead, headToXml, hk, takeWhile_headKids, dropWhile_headKids]
  simp [sr, allowedAttrs, vVariable, vLink, variableToXml, linkToXml, elemKids, nameAttr,
    hrefAttr, xsiNs]
  constructor
  · intro v hm; exact hv v hm
  · intro l hm; exact hl l hm

theorem xmlValid_toXml (lx : XsdLex) (d : SrDoc) (hd : d.BooleanHeadOk) (hl : d.LexOk lx) :
    xmlValid sparqlNs lx (toXml d) = true := by
  obtain ⟨hv, hk, hb⟩ := hl
  obtain ⟨hh, b⟩ := d
  have hh' := vHead_headToXml lx hh hv hk
  cases b with
  | bindings sols =>
    have hr : elemKids [headToXml hh, XNode.elem (sr "results") [] (sols.map resultToXml)]
        = some [headToXml hh, XNode.elem (sr "results") [] (sols.map resultToXml)] :=
      elemKids_of_all _ (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> rfl)
    have hk2 : elemKids (sols.map resultToXml) = some (sols.map resultToXml) := by
      apply elemKids_of_all
      intro x hx
      simp at hx
      obtain ⟨p, _, rfl⟩ := hx
      rfl
    simp only [toXml, xmlValid, hr]
    simp [sr, allowedAttrs, hh', vResults, hk2]
    left
    intro μ hm
    exact vResult_resultToXml lx μ (hb μ hm)
  | boolean v =>
    have hr : elemKids [headToXml hh, booleanToXml v] = some [headToXml hh, booleanToXml v] :=
      elemKids_of_all _ (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> rfl)
    simp only [toXml, xmlValid, hr]
    cases v
    · simp [sr, allowedAttrs, hh', vResults, vBoolean, booleanToXml, textContent, parse_false]
    · simp [sr, allowedAttrs, hh', vResults, vBoolean, booleanToXml, textContent, parse_true]

end Owl2Verify.SemWeb.Full.SparqlResults
