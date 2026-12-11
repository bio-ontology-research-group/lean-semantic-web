import Owl2Verify.SemWeb.Full.RifBldCore.XmlSchema

/-!
# RIF-BLD §4.1–4.3.3: xml:lang, the Prefix/Base treatment (entities, xml:base), Example 8 in full;
# RIF-Core Appendix 11 (media type)

* §4.1 "The xml:lang attribute ... is allowed only in association with constants of the type
  rdf:plainLiteral. A compliant implementation MUST ignore the xml:lang attribute if the type of
  the Const is not rdf:plainLiteral." (`xmlLangOK`, `ignoreXmlLang`).
* §4.2/§4.3.2 "RIF-BLD also allows other treatments of Prefix and Base provided that they produce
  equivalent XML documents. One such treatment ... Each Prefix declaration becomes an ENTITY
  declaration ... The Base directive is mapped to the xml:base attribute ... Compact URIs of the
  form prefix:suffix are then mapped to &prefix;suffix." (`XDoc`, `chiDocEnt`, `readXDoc`).
* Relative IRIs: "The base IRI specified as the value of that attribute applies to content of the
  RIF/XML element that deals with rif:iri constants, namely to relative-IRI content of the
  <Const type="&rif;iri"> element as well as symbol spaces, loation, and profile" (§4.2);
  RIF-DTB §2.2.3 (normative, cited by BLD): "Relative IRIs are combined with base IRIs as per
  [RFC-3986] using only the basic algorithm in Section 5.2." That algorithm (RFC 3986 §5.2.1–5.2.4
  and the recomposition of §5.3, with the parse of Appendix B) is transcribed here (`resolve`),
  checked against the RFC's own examples (§5.4).

Modelling notes. Entity expansion is the XML 1.0 replacement of `&name;` by the declared
replacement text (plus the five predefined entities), applied to text and attribute values; the
replacement texts here contain no further references. `removeDotSegments` runs with fuel equal to
the input length plus one, enough because every step of the RFC 3986 §5.2.4 loop shortens the
input buffer.
-/

namespace Owl2Verify.SemWeb.Full.RifBldCore
namespace XmlTreatment

open Examples XmlSchema

/-! ### §4.1 xml:lang -/

/-- The IRI of `rdf:PlainLiteral` (RIF-DTB; the BLD text writes "rdf:plainLiteral"). -/
def rdfPlainLiteral : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral"

mutual
/-- §4.1 "It is allowed only in association with constants of the type rdf:plainLiteral": every
`Const` element carrying `xml:lang` has type `rdf:PlainLiteral`. -/
def xmlLangOK : XNode → Bool
  | .text _ => true
  | .elem t as ks =>
      (t != "Const" || !(as.any (·.1 == "xml:lang")) ||
        as.any (fun a => a.1 == "type" && a.2 == rdfPlainLiteral)) && xmlLangOKL ks
/-- List version. -/
def xmlLangOKL : List XNode → Bool
  | [] => true
  | k :: ks => xmlLangOK k && xmlLangOKL ks
end

mutual
/-- §4.1 "A compliant implementation MUST ignore the xml:lang attribute if the type of the Const
is not rdf:plainLiteral": the tree a consumer must work with. -/
def ignoreXmlLang : XNode → XNode
  | .text s => .text s
  | .elem t as ks =>
      let as' := if t == "Const" && !(as.any fun a => a.1 == "type" && a.2 == rdfPlainLiteral)
        then as.filter (·.1 != "xml:lang") else as
      .elem t as' (ignoreXmlLangL ks)
/-- List version. -/
def ignoreXmlLangL : List XNode → List XNode
  | [] => []
  | k :: ks => ignoreXmlLang k :: ignoreXmlLangL ks
end

/-- `xml:lang` on an `xs:string` constant is not allowed (but schema-valid: BLDCond.xsd declares
`<xs:attribute ref="xml:lang"/>` on every `Const`), and a consumer drops it; on a plain literal it
is allowed and kept. -/
example :
    let s : XNode := .elem "Const" [("type", xsNs ++ "string"), ("xml:lang", "en")] [.text "hi"]
    let p : XNode := .elem "Const" [("type", rdfPlainLiteral), ("xml:lang", "en")] [.text "hi"]
    xmlLangOK s = false ∧ valid lex0 .bld s = true ∧
    XNode.beq (ignoreXmlLang s) (.elem "Const" [("type", xsNs ++ "string")] [.text "hi"]) = true ∧
    xmlLangOK p = true ∧ XNode.beq (ignoreXmlLang p) p = true := by decide

/-! ### RFC 3986 §5.2: reference resolution (delegated by RIF-DTB §2.2.3) -/

/-- Characters as a list. -/
abbrev CS := List Char

/-- Split at the first character satisfying `stop`. -/
def spanUntil (stop : Char → Bool) : CS → CS × CS
  | [] => ([], [])
  | c :: cs => if stop c then ([], c :: cs) else
      let r := spanUntil stop cs; (c :: r.1, r.2)

/-- The five components of a URI reference (RFC 3986 §3, §5.2.1). -/
structure Ref where
  scheme : Option CS
  authority : Option CS
  path : CS
  query : Option CS
  fragment : Option CS

/-- RFC 3986 Appendix B: `^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?`. -/
def parseRef (s : CS) : Ref :=
  let p0 := spanUntil (fun c => c == ':' || c == '/' || c == '?' || c == '#') s
  let (scheme, r1) : Option CS × CS := match p0.2 with
    | ':' :: r => if p0.1.isEmpty then (none, s) else (some p0.1, r)
    | _ => (none, s)
  let (auth, r2) : Option CS × CS := match r1 with
    | '/' :: '/' :: r =>
        let a := spanUntil (fun c => c == '/' || c == '?' || c == '#') r; (some a.1, a.2)
    | _ => (none, r1)
  let p3 := spanUntil (fun c => c == '?' || c == '#') r2
  let (query, r4) : Option CS × CS := match p3.2 with
    | '?' :: r => let q := spanUntil (· == '#') r; (some q.1, q.2)
    | _ => (none, p3.2)
  let frag : Option CS := match r4 with | '#' :: r => some r | _ => none
  ⟨scheme, auth, p3.1, query, frag⟩

/-- §5.2.4 step 2C/2D helper: "removing the last segment and its preceding "/" (if any) from the
output buffer". -/
def dropLastSeg (out : CS) : CS :=
  ((out.reverse.dropWhile (· != '/')).drop 1).reverse

/-- §5.2.4 Remove Dot Segments, the loop of step 2 (rules A–E) with fuel. -/
def rds : Nat → CS → CS → CS
  | 0, _, out => out
  | _ + 1, [], out => out
  | n + 1, '.' :: '.' :: '/' :: r, out => rds n r out
  | n + 1, '.' :: '/' :: r, out => rds n r out
  | n + 1, '/' :: '.' :: '/' :: r, out => rds n ('/' :: r) out
  | n + 1, ['/', '.'], out => rds n ['/'] out
  | n + 1, '/' :: '.' :: '.' :: '/' :: r, out => rds n ('/' :: r) (dropLastSeg out)
  | n + 1, ['/', '.', '.'], out => rds n ['/'] (dropLastSeg out)
  | n + 1, ['.'], out => rds n [] out
  | n + 1, ['.', '.'], out => rds n [] out
  | n + 1, c :: r, out =>
      let s := spanUntil (· == '/') r
      rds n s.2 (out ++ c :: s.1)

/-- §5.2.4 `remove_dot_segments`. -/
def removeDotSegments (p : CS) : CS := rds (p.length + 1) p []

/-- §5.2.3 Merge Paths. -/
def merge (base : Ref) (rel : CS) : CS :=
  if base.authority.isSome && base.path.isEmpty then '/' :: rel
  else ((base.path.reverse.dropWhile (· != '/')).reverse) ++ rel

/-- §5.2.2 Transform References (strict). -/
def transform (B R : Ref) : Ref :=
  if R.scheme.isSome then
    ⟨R.scheme, R.authority, removeDotSegments R.path, R.query, R.fragment⟩
  else if R.authority.isSome then
    ⟨B.scheme, R.authority, removeDotSegments R.path, R.query, R.fragment⟩
  else if R.path.isEmpty then
    ⟨B.scheme, B.authority, B.path, if R.query.isSome then R.query else B.query, R.fragment⟩
  else if R.path.head? == some '/' then
    ⟨B.scheme, B.authority, removeDotSegments R.path, R.query, R.fragment⟩
  else
    ⟨B.scheme, B.authority, removeDotSegments (merge B R.path), R.query, R.fragment⟩

/-- §5.3 Component Recomposition. -/
def recompose (T : Ref) : CS :=
  (match T.scheme with | some s => s ++ [':'] | none => []) ++
  (match T.authority with | some a => '/' :: '/' :: a | none => []) ++ T.path ++
  (match T.query with | some q => '?' :: q | none => []) ++
  (match T.fragment with | some f => '#' :: f | none => [])

/-- Resolve a reference against a base IRI (RIF-DTB §2.2.3, RFC 3986 §5.2). -/
def resolve (base rel : String) : String :=
  String.ofList (recompose (transform (parseRef base.toList) (parseRef rel.toList)))

/-- RFC 3986 §5.4.1 "Normal Examples" (base `http://a/b/c/d;p?q`), all 23. -/
theorem rfc3986_normal_examples :
    let r := resolve "http://a/b/c/d;p?q"
    r "g:h" = "g:h" ∧ r "g" = "http://a/b/c/g" ∧ r "./g" = "http://a/b/c/g" ∧
    r "g/" = "http://a/b/c/g/" ∧ r "/g" = "http://a/g" ∧ r "//g" = "http://g" ∧
    r "?y" = "http://a/b/c/d;p?y" ∧ r "g?y" = "http://a/b/c/g?y" ∧
    r "#s" = "http://a/b/c/d;p?q#s" ∧ r "g#s" = "http://a/b/c/g#s" ∧
    r "g?y#s" = "http://a/b/c/g?y#s" ∧ r ";x" = "http://a/b/c/;x" ∧
    r "g;x" = "http://a/b/c/g;x" ∧ r "g;x?y#s" = "http://a/b/c/g;x?y#s" ∧
    r "" = "http://a/b/c/d;p?q" ∧ r "." = "http://a/b/c/" ∧ r "./" = "http://a/b/c/" ∧
    r ".." = "http://a/b/" ∧ r "../" = "http://a/b/" ∧ r "../g" = "http://a/b/g" ∧
    r "../.." = "http://a/" ∧ r "../../" = "http://a/" ∧ r "../../g" = "http://a/g" := by
  decide

/-- RFC 3986 §5.4.2 "Abnormal Examples" (a sample of twelve). -/
theorem rfc3986_abnormal_examples :
    let r := resolve "http://a/b/c/d;p?q"
    r "../../../g" = "http://a/g" ∧ r "../../../../g" = "http://a/g" ∧
    r "/./g" = "http://a/g" ∧ r "/../g" = "http://a/g" ∧ r "g." = "http://a/b/c/g." ∧
    r ".g" = "http://a/b/c/.g" ∧ r "g.." = "http://a/b/c/g.." ∧ r "..g" = "http://a/b/c/..g" ∧
    r "./../g" = "http://a/b/g" ∧ r "./g/." = "http://a/b/c/g/" ∧
    r "g/./h" = "http://a/b/c/g/h" ∧ r "g/../h" = "http://a/b/c/h" := by
  decide

/-- Observation (new): RIF-BLD §1 says of Example 1 "The Base directive expands these relative
IRIs to "http://example.com/people#Mary"^^rif:iri and "http://example.com/people#John"^^rif:iri",
but the normative resolution that BLD delegates to (RIF-DTB §2.2.3: RFC 3986 §5.2, basic
algorithm) drops the base's fragment and its last path segment: `<John>` against
`Base(<http://example.com/people#>)` is `http://example.com/John`. The same holds for Examples 4,
5 and 8 (`<John>`, `<Fred>`, and the relative `John`/`Fred` constants under `xml:base`). The
Lean examples follow the expansion stated in §1 (`ppl "John"`). -/
theorem base_people_hash :
    resolve "http://example.com/people#" "John" = "http://example.com/John" ∧
    resolve "http://example.com/people#" "Mary" = "http://example.com/Mary" ∧
    resolve "http://example.com/people#" "John" ≠ "http://example.com/people#John" := by
  decide

/-! ### §4.2 / §4.3.2 the entity and xml:base treatment of Prefix and Base -/

/-- XML 1.0 predefined entities. -/
def predefined : List (String × String) :=
  [("lt", "<"), ("gt", ">"), ("amp", "&"), ("apos", "'"), ("quot", "\"")]

/-- Replace each entity reference `&name;` with its replacement text (declared entities first,
then the predefined ones); fuel = input length. -/
def expandCS (ents : List (String × String)) : Nat → CS → CS
  | 0, s => s
  | _ + 1, [] => []
  | n + 1, '&' :: r =>
      let p := spanUntil (· == ';') r
      match p.2 with
      | ';' :: rest =>
          match lookupS (String.ofList p.1) (ents ++ predefined) with
          | some v => v.toList ++ expandCS ents n rest
          | none => '&' :: expandCS ents n r
      | _ => '&' :: expandCS ents n r
  | n + 1, c :: r => c :: expandCS ents n r
where
  /-- Find an entity. -/
  lookupS (k : String) : List (String × String) → Option String
    | [] => none
    | (a, v) :: t => if a == k then some v else lookupS k t

/-- Entity expansion on a string. -/
def expandStr (ents : List (String × String)) (s : String) : String :=
  String.ofList (expandCS ents s.toList.length s.toList)

mutual
/-- Entity expansion on a tree (text content and attribute values). -/
def expandTree (ents : List (String × String)) : XNode → XNode
  | .text s => .text (expandStr ents s)
  | .elem t as ks => .elem t (as.map fun a => (a.1, expandStr ents a.2)) (expandTreeL ents ks)
/-- List version. -/
def expandTreeL (ents : List (String × String)) : List XNode → List XNode
  | [] => []
  | k :: ks => expandTree ents k :: expandTreeL ents ks
end

/-- `prefix:suffix ↦ &prefix;suffix`: write an IRI with the first declared entity whose value
is a proper prefix. -/
def compactStr (ents : List (String × String)) (s : String) : String :=
  match ents.find? (fun e => e.2.toList.isPrefixOf s.toList && s != e.2) with
  | some (n, v) => "&" ++ n ++ ";" ++ String.ofList (s.toList.drop v.toList.length)
  | none => s

mutual
/-- Compact the IRIs of a χ image: the text of `rif:iri` constants and every `type` attribute. -/
def compactTree (ents : List (String × String)) : XNode → XNode
  | .text s => .text s
  | .elem t as ks =>
      let isIri := t == "Const" && as.any (fun a => a.1 == "type" && a.2 == rifIri)
      .elem t (as.map fun a => if a.1 == "type" then (a.1, compactStr ents a.2) else a)
        (if isIri then ks.map (fun | .text s => .text (compactStr ents s) | k => k)
         else compactTreeL ents ks)
/-- List version. -/
def compactTreeL (ents : List (String × String)) : List XNode → List XNode
  | [] => []
  | k :: ks => compactTree ents k :: compactTreeL ents ks
end

/-- An XML document with an internal DTD subset of entity declarations. -/
structure XDoc where
  entities : List (String × String)
  root : XNode

/-- §4.3.2 "Each Prefix declaration becomes an ENTITY declaration". -/
def entitiesOf (ds : List Directive) : List (String × String) :=
  ds.filterMap fun | .pfx n i => some (n, i) | _ => none

/-- The Base directive's IRI, if any. -/
def baseOf (ds : List Directive) : Option String :=
  ds.findSome? fun | .base i => some i | _ => none

/-- Add an attribute to the document element. -/
def addAttr (a : String × String) : XNode → XNode
  | .elem t as ks => .elem t (as ++ [a]) ks
  | n => n

/-- §4.3.2, the alternative treatment of Example 8: entities for the prefixes, `xml:base` on
`Document` for the Base, and `&prefix;suffix` for compact IRIs; applied to χ of the expanded
document. -/
def chiDocEnt (d : Document) : XDoc :=
  let ents := entitiesOf d.directives
  let r := compactTree ents (chiDoc d)
  ⟨ents, match baseOf d.directives with | some b => addAttr ("xml:base", b) r | none => r⟩

mutual
/-- Make the IRIs of a tree absolute against a base (§4.2: the content of `<Const type="&rif;iri">`,
symbol spaces (`type` attributes), `location` and `profile`). -/
def absolutize (res : String → String → String) (b : String) : XNode → XNode
  | .text s => .text s
  | .elem t as ks =>
      let isIri := t == "Const" && as.any (fun a => a.1 == "type" && a.2 == rifIri)
      let isLoc := t == "location" || t == "profile"
      .elem t (as.map fun a => if a.1 == "type" then (a.1, res b a.2) else a)
        (if isIri || isLoc then ks.map (fun | .text s => .text (res b s) | k => k)
         else absolutizeL res b ks)
/-- List version. -/
def absolutizeL (res : String → String → String) (b : String) : List XNode → List XNode
  | [] => []
  | k :: ks => absolutize res b k :: absolutizeL res b ks
end

/-- How a reader sees an `XDoc`: expand the entities, take the `xml:base` of the document element,
resolve relative IRIs against it, and drop the attributes of the document element that are not
part of the RIF content (`xml:base`, namespace declarations). -/
def readXDoc (res : String → String → String) (x : XDoc) : XNode :=
  match expandTree x.entities x.root with
  | .elem t as ks =>
      let b := (as.find? (·.1 == "xml:base")).map (·.2)
      let body := XNode.elem t [] ks
      match b with
      | some b => absolutize res b body
      | none => body
  | n => n

/-! ### Example 8 in full -/

/-- `<Const type="&rif;iri">` with an arbitrary content. -/
def xi (s : String) : XNode := xc s
/-- A positional atom/expression with `rif:iri` operator. -/
def xatom (tag op : String) (args : List XNode) : XNode :=
  el tag [el "op" [xi op], elo "args" args]

/-- Example 8's `<Document>` as printed (relative `John`/`Fred`, `&cpt;`-style IRIs written
expanded except where the text is relative), with the document element's attributes. `j` and `f`
are the contents written for John and Fred. -/
def ex8tree (cpt' dc func' pred' xs' j f : String) : XNode :=
  el "Document" [el "payload" [el "Group" [
    el "id" [xi "http://sample.org"],
    el "meta" [el "Frame" [
      el "object" [.elem "Const" [("type", rifLocal)] [.text "pd"]],
      elo "slot" [xi (dc ++ "publisher"), xi "http://www.w3.org/"],
      elo "slot" [xi (dc ++ "date"), .elem "Const" [("type", xs' ++ "date")] [.text "2008-04-04"]]]],
    el "sentence" [el "Forall" [
      el "declare" [xv "item"], el "declare" [xv "deliverydate"],
      el "declare" [xv "scheduledate"], el "declare" [xv "diffduration"],
      el "declare" [xv "diffdays"],
      el "formula" [el "Implies" [
        el "if" [el "And" [
          el "formula" [xatom "Atom" (cpt' ++ "perishable") [xv "item"]],
          el "formula" [xatom "Atom" (cpt' ++ "delivered") [xv "item", xv "deliverydate", xi j]],
          el "formula" [xatom "Atom" (cpt' ++ "scheduled") [xv "item", xv "scheduledate"]],
          el "formula" [el "Equal" [el "left" [xv "diffduration"], el "right" [el "External" [
            el "content" [xatom "Expr" (func' ++ "subtract-dateTimes")
              [xv "deliverydate", xv "scheduledate"]]]]]],
          el "formula" [el "Equal" [el "left" [xv "diffdays"], el "right" [el "External" [
            el "content" [xatom "Expr" (func' ++ "days-from-duration") [xv "diffduration"]]]]]],
          el "formula" [el "External" [el "content" [xatom "Atom" (pred' ++ "numeric-greater-than")
            [xv "diffdays", .elem "Const" [("type", xs' ++ "integer")] [.text "10"]]]]]]],
        el "then" [xatom "Atom" (cpt' ++ "reject") [xi j, xv "item"]]]]]],
    el "sentence" [el "Forall" [
      el "declare" [xv "item"],
      el "formula" [el "Implies" [
        el "if" [xatom "Atom" (cpt' ++ "unsolicited") [xv "item"]],
        el "then" [xatom "Atom" (cpt' ++ "reject") [xi f, xv "item"]]]]]]]]]

/-- Example 8's entity declarations (`<!DOCTYPE Document [...]>`). -/
def ex8ents : List (String × String) :=
  [("cpt", "http://example.com/concepts#"), ("dc", "http://purl.org/dc/terms/"),
   ("rif", "http://www.w3.org/2007/rif#"), ("func", "http://www.w3.org/2007/rif-builtin-function#"),
   ("pred", "http://www.w3.org/2007/rif-builtin-predicate#"),
   ("xs", "http://www.w3.org/2001/XMLSchema#")]

/-- Example 8 as printed: entity references unexpanded, relative `John`/`Fred`, and the
attributes `xml:base`, `xmlns`, `xmlns:xsi`, `xmlns:xs` on `Document`. -/
def ex8printed : XDoc :=
  ⟨ex8ents, match ex8tree "&cpt;" "&dc;" "&func;" "&pred;" "&xs;" "John" "Fred" with
    | .elem t _ ks => .elem t [("xml:base", "http://example.com/people#"),
        ("xmlns", "http://www.w3.org/2007/rif#"),
        ("xmlns:xsi", "http://www.w3.org/2001/XMLSchema-instance"),
        ("xmlns:xs", "http://www.w3.org/2001/XMLSchema#")] (ks.map (compactTypes ·))
    | n => n⟩
where
  /-- The printed `type` attributes use `&rif;` and `&xs;`. -/
  compactTypes (k : XNode) : XNode := compactTree [("rif", "http://www.w3.org/2007/rif#"),
    ("xs", "http://www.w3.org/2001/XMLSchema#")] k

/-- Example 5/8's document, with its directives (the presentation side). -/
def ex8doc : Document :=
  { directives := [.base "http://example.com/people#",
      .pfx "cpt" "http://example.com/concepts#", .pfx "dc" "http://purl.org/dc/terms/",
      .pfx "rif" "http://www.w3.org/2007/rif#",
      .pfx "func" "http://www.w3.org/2007/rif-builtin-function#",
      .pfx "pred" "http://www.w3.org/2007/rif-builtin-predicate#",
      .pfx "xs" "http://www.w3.org/2001/XMLSchema#"],
    group := some ex5 }

/-- Example 8 checked in full: χ[bld] of Example 5's document (constants expanded as §1 states,
`people#John`) equals Example 8's tree with entities expanded and `John`/`Fred` completed by
plain concatenation with the base. -/
theorem chi_example8 :
    XNode.beq (chiDoc ex8doc)
      (ex8tree "http://example.com/concepts#" "http://purl.org/dc/terms/"
        "http://www.w3.org/2007/rif-builtin-function#" "http://www.w3.org/2007/rif-builtin-predicate#"
        "http://www.w3.org/2001/XMLSchema#" "http://example.com/people#John"
        "http://example.com/people#Fred") = true := by
  decide

/-- Example 8 as printed, read by an XML processor (entities expanded, `xml:base` applied with
the RFC 3986 algorithm): the constants become `http://example.com/John` and
`http://example.com/Fred`, so the printed XML is not the χ image of the document §1 describes
(see `base_people_hash`); it is the χ image of the same document with `http://example.com/John`
and `http://example.com/Fred`. -/
theorem example8_read :
    XNode.beq (readXDoc resolve ex8printed) (chiDoc ex8doc) = false ∧
    XNode.beq (readXDoc resolve ex8printed)
      (ex8tree "http://example.com/concepts#" "http://purl.org/dc/terms/"
        "http://www.w3.org/2007/rif-builtin-function#" "http://www.w3.org/2007/rif-builtin-predicate#"
        "http://www.w3.org/2001/XMLSchema#" "http://example.com/John"
        "http://example.com/Fred") = true := by
  decide

/-- The §4.3.2 entity/xml:base treatment produces an equivalent XML document for Example 5's
document: reading it back gives χ of the expanded document. -/
theorem chiDocEnt_example8 :
    XNode.beq (readXDoc resolve (chiDocEnt ex8doc)) (chiDoc ex8doc) = true ∧
    (chiDocEnt ex8doc).entities = ex8ents := by
  decide +kernel

/-- Observation (new): the `xml:base` attribute that §4.2 puts on `<Document>` ("A Base directive
in the presentation syntax becomes an xml:base attribute [XML-Base] in the XML Document tag") is
not declared in BLDRule.xsd or CoreRule.xsd (`Document` has no attribute declarations and no
attribute wildcard), so Example 8 as printed is not a valid BLD (or Core) document; without
`xml:base` it is valid in both. -/
theorem example8_xml_base_invalid :
    valid lex0 .bld (expandTree ex8ents ex8printed.root) = false ∧
    valid lex0 .core (expandTree ex8ents ex8printed.root) = false ∧
    valid lex0 .bld (readXDoc resolve ex8printed) = true ∧
    valid lex0 .core (readXDoc resolve ex8printed) = true := by
  decide

/-! ### RIF-Core Appendix 11: media type registration -/

/-- "Type name: application", "Subtype name: rif+xml", "Required parameters: none", "Optional
parameters: charset", "File extension(s): .rif (or .xml)", "Macintosh file type code(s): "TEXT"",
the namespace given as the magic-number hint. -/
structure MediaType where
  typeName : String
  subtype : String
  required : List String
  optional : List String
  extensions : List String
  macType : String
  ns : String

/-- The registration's data. -/
def rifMediaType : MediaType :=
  ⟨"application", "rif+xml", [], ["charset"], [".rif", ".xml"], "TEXT",
   "http://www.w3.org/2007/rif#"⟩

/-- The registration's hex form "For utf-8, the hex is: 68 74 74 70 3a 2f 2f 77 77 77 2e 77 33 2e
6f 72". -/
def magicHex : List Nat := [0x68, 0x74, 0x74, 0x70, 0x3a, 0x2f, 0x2f, 0x77, 0x77, 0x77, 0x2e,
  0x77, 0x33, 0x2e, 0x6f, 0x72]

/-- Observation (new, editorial): the hex string is only the first 16 bytes of the 27-byte
namespace `http://www.w3.org/2007/rif#` ("http://www.w3.or"), a prefix shared by every W3C
namespace, so it does not identify RIF. -/
theorem magic_is_prefix_only :
    magicHex = (rifMediaType.ns.toList.map Char.toNat).take 16 ∧
    rifMediaType.ns.toList.length = 27 ∧
    String.ofList (magicHex.map Char.ofNat) = "http://www.w3.or" := by decide

end XmlTreatment
end Owl2Verify.SemWeb.Full.RifBldCore
