/-!
  Owl2Verify.SemWeb.Full.SchemaOrg.RdfaLite
  Data model page, "Mapping to RDFa Lite": the attribute rewriting from Microdata to RDFa Lite
  ("itemprop is replaced with property. itemscope is dropped. itemtype is replaced with typeof.
  In addition, the attribute value pair vocab="https://schema.org/" is added to the body or some
  other enclosing tag."), and the page's Product sample.

  Simplified: Microdata and RDFa Lite processing are other specifications.  Only the attributes
  the section uses are modelled, an element's text content is given directly, relative URLs are
  not resolved, and the extraction of triples is the plain reading of the two attribute sets
  (an item / `typeof` element starts a new node, `itemprop` / `property` adds a triple from the
  enclosing node, `src`/`href` give IRI values, otherwise the text is the value).  Strings are
  handled as `List Char` so that the kernel can evaluate the checks.
-/

namespace Owl2Verify.SemWeb.Full.SchemaOrg
namespace RdfaLite

/-- The attributes the section uses. -/
inductive Attr where
  | itemprop (v : List Char)
  | itemscope
  | itemtype (v : List Char)
  | property (v : List Char)
  | typeof (v : List Char)
  | vocab (v : List Char)
  | src (v : List Char)
  | href (v : List Char)
  deriving DecidableEq, Repr

/-- An element: tag, attributes, its own text, children. -/
inductive Elem where
  | mk (tag : List Char) (attrs : List Attr) (text : List Char) (children : List Elem)

/-- Drop a prefix if present. -/
def stripPrefix : List Char → List Char → Option (List Char)
  | [], s => some s
  | _ :: _, [] => none
  | c :: cs, d :: ds => if c = d then stripPrefix cs ds else none

/-- Shorten a type IRI relative to the vocabulary (`https://schema.org/Product` to `Product`).
    Choice: the sample writes `typeof="Product"`, so the replacement of `itemtype` by `typeof`
    is read as also making the value relative to the added `vocab`. -/
def shorten (vocab v : List Char) : List Char := (stripPrefix vocab v).getD v

/-- The rewriting of one attribute: "itemprop is replaced with property. itemscope is dropped.
    itemtype is replaced with typeof." -/
def rewriteAttr (vocab : List Char) : Attr → List Attr
  | .itemprop v => [.property v]
  | .itemscope => []
  | .itemtype v => [.typeof (shorten vocab v)]
  | a => [a]

mutual
/-- Rewrite every element. -/
def rewrite (vocab : List Char) : Elem → Elem
  | .mk t as x cs => .mk t (as.flatMap (rewriteAttr vocab)) x (rewriteList vocab cs)
def rewriteList (vocab : List Char) : List Elem → List Elem
  | [] => []
  | e :: es => rewrite vocab e :: rewriteList vocab es
end

/-- "the attribute value pair vocab="https://schema.org/" is added to the body or some other
    enclosing tag" (here: the outermost element given). -/
def addVocab (vocab : List Char) : Elem → Elem
  | .mk t as x cs => .mk t (.vocab vocab :: as) x cs

/-- The Microdata to RDFa Lite mapping. -/
def toRdfaLite (vocab : List Char) (e : Elem) : Elem := addVocab vocab (rewrite vocab e)

/-! ### Rendering, to compare documents -/

def renderAttr : Attr → List Char
  | .itemprop v => "itemprop=".toList ++ v
  | .itemscope => "itemscope".toList
  | .itemtype v => "itemtype=".toList ++ v
  | .property v => "property=".toList ++ v
  | .typeof v => "typeof=".toList ++ v
  | .vocab v => "vocab=".toList ++ v
  | .src v => "src=".toList ++ v
  | .href v => "href=".toList ++ v

mutual
/-- A flat token list for an element tree. -/
def render : Elem → List (List Char)
  | .mk t as x cs => (t :: as.map renderAttr) ++ [x] ++ renderList cs ++ ["/".toList]
def renderList : List Elem → List (List Char)
  | [] => []
  | e :: es => render e ++ renderList es
end

/-! ### Triples -/

/-- Objects: a new node, an IRI, a literal. -/
inductive RObj where
  | node (k : Nat)
  | iri (s : List Char)
  | lit (s : List Char)
  deriving DecidableEq, Repr

/-- A triple from node `s`. Type triples use the predicate `rdf:type`. -/
structure RTriple where
  s : Nat
  p : List Char
  o : RObj
  deriving DecidableEq, Repr

/-- How a syntax marks items, properties, types and the vocabulary. -/
structure Dialect where
  propName : List Attr → Option (List Char)
  isItem : List Attr → Bool
  typeOf : List Attr → Option (List Char)
  /-- the vocabulary for this element's own property name -/
  ownBase : List Char → List Attr → List Char
  /-- the vocabulary passed to the children -/
  childBase : List Char → List Attr → List Char

/-- Expand a name against a vocabulary unless it is already an absolute IRI (contains ':'). -/
def expand (base n : List Char) : List Char := if n.contains ':' then n else base ++ n

/-- The vocabulary of a Microdata type: the type IRI up to its last '/'. -/
def typeVocab (t : List Char) : List Char := (t.reverse.dropWhile (· != '/')).reverse

def findAttr {α : Type} (f : Attr → Option α) : List Attr → Option α
  | [] => none
  | a :: as => match f a with
    | some v => some v
    | none => findAttr f as

/-- Microdata: `itemscope` makes an item, `itemtype` types it (and fixes the vocabulary of its
    properties), `itemprop` names a property. -/
def microdata : Dialect where
  propName := findAttr fun | .itemprop v => some v | _ => none
  isItem as := as.contains .itemscope
  typeOf := findAttr fun | .itemtype v => some v | _ => none
  ownBase b _ := b
  childBase b as := match findAttr (fun | .itemtype v => some v | _ => none) as with
    | some t => typeVocab t
    | none => b

/-- RDFa Lite: `typeof` makes and types a node, `property` names a property, `vocab` sets the
    vocabulary for the element and its descendants. -/
def rdfaLite : Dialect where
  propName := findAttr fun | .property v => some v | _ => none
  isItem as := (findAttr (fun | .typeof v => some v | _ => none) as).isSome
  typeOf := findAttr fun | .typeof v => some v | _ => none
  ownBase b as := (findAttr (fun | .vocab v => some v | _ => none) as).getD b
  childBase b as := (findAttr (fun | .vocab v => some v | _ => none) as).getD b

/-- The value of a non-item property element. -/
def valueOf (as : List Attr) (txt : List Char) : RObj :=
  match findAttr (fun | .src v => some v | .href v => some v | _ => none) as with
  | some u => .iri u
  | none => .lit txt

mutual
/-- Extract triples; `subj` is the enclosing node, `next` the next fresh node number. -/
def walk (D : Dialect) (base : List Char) (subj : Option Nat) (next : Nat) :
    Elem → List RTriple × Nat
  | .mk _ as txt cs =>
    let pb := D.ownBase base as
    let cb := D.childBase base as
    if D.isItem as then
      let k := next
      let tyT := match D.typeOf as with
        | some t => [⟨k, "rdf:type".toList, .iri (expand cb t)⟩]
        | none => []
      let propT := match subj, D.propName as with
        | some s, some p => [⟨s, expand pb p, .node k⟩]
        | _, _ => []
      let r := walkList D cb (some k) (next + 1) cs
      (propT ++ tyT ++ r.1, r.2)
    else
      let propT := match subj, D.propName as with
        | some s, some p => [⟨s, expand pb p, valueOf as txt⟩]
        | _, _ => []
      let r := walkList D cb subj next cs
      (propT ++ r.1, r.2)
def walkList (D : Dialect) (base : List Char) (subj : Option Nat) (next : Nat) :
    List Elem → List RTriple × Nat
  | [] => ([], next)
  | e :: es =>
    let r := walk D base subj next e
    let r' := walkList D base subj r.2 es
    (r.1 ++ r'.1, r'.2)
end

def extract (D : Dialect) (e : Elem) : List RTriple := (walk D [] none 0 e).1

/-! ### The Product sample of the section -/

def s (x : String) : List Char := x.toList
def el (t : String) (as : List Attr) (x : String) (cs : List Elem) : Elem := .mk (s t) as (s x) cs

/-- The RDFa Lite sample as printed on the page. -/
def rdfaSample : Elem :=
  el "div" [.vocab (s "https://schema.org/"), .typeof (s "Product")] "" [
    el "img" [.property (s "image"), .src (s "dell-30in-lcd.jpg")] "" [],
    el "span" [.property (s "name")] "Dell UltraSharp 30\" LCD Monitor" [],
    el "div" [.property (s "aggregateRating"), .typeof (s "AggregateRating")] "" [
      el "span" [.property (s "ratingValue")] "87" [],
      el "span" [.property (s "bestRating")] "100" [],
      el "span" [.property (s "ratingCount")] "24" []],
    el "div" [.property (s "offers"), .typeof (s "AggregateOffer")] "" [
      el "span" [.property (s "lowPrice")] "$1250" [],
      el "span" [.property (s "highPrice")] "$1495" [],
      el "span" [.property (s "offerCount")] "8" []],
    el "div" [.property (s "offers"), .typeof (s "Offer")] "" [
      el "a" [.property (s "url"), .href (s "save-a-lot-monitors.com/dell-30.html")]
        "Save A Lot Monitors - $1250" []],
    el "div" [.property (s "offers"), .typeof (s "Offer")] "" [
      el "a" [.property (s "url"), .href (s "jondoe-gadgets.com/dell-30.html")]
        "Jon Doe's Gadgets - $1350" []]]

/-- The Microdata version (not printed on the page; reconstructed by reversing the stated
    rules: property to itemprop, typeof to itemscope plus itemtype, vocab removed). -/
def microdataSample : Elem :=
  el "div" [.itemscope, .itemtype (s "https://schema.org/Product")] "" [
    el "img" [.itemprop (s "image"), .src (s "dell-30in-lcd.jpg")] "" [],
    el "span" [.itemprop (s "name")] "Dell UltraSharp 30\" LCD Monitor" [],
    el "div" [.itemprop (s "aggregateRating"), .itemscope,
      .itemtype (s "https://schema.org/AggregateRating")] "" [
      el "span" [.itemprop (s "ratingValue")] "87" [],
      el "span" [.itemprop (s "bestRating")] "100" [],
      el "span" [.itemprop (s "ratingCount")] "24" []],
    el "div" [.itemprop (s "offers"), .itemscope, .itemtype (s "https://schema.org/AggregateOffer")] "" [
      el "span" [.itemprop (s "lowPrice")] "$1250" [],
      el "span" [.itemprop (s "highPrice")] "$1495" [],
      el "span" [.itemprop (s "offerCount")] "8" []],
    el "div" [.itemprop (s "offers"), .itemscope, .itemtype (s "https://schema.org/Offer")] "" [
      el "a" [.itemprop (s "url"), .href (s "save-a-lot-monitors.com/dell-30.html")]
        "Save A Lot Monitors - $1250" []],
    el "div" [.itemprop (s "offers"), .itemscope, .itemtype (s "https://schema.org/Offer")] "" [
      el "a" [.itemprop (s "url"), .href (s "jondoe-gadgets.com/dell-30.html")]
        "Jon Doe's Gadgets - $1350" []]]

/-- Applying the four rules to the Microdata version gives the printed RDFa Lite sample. -/
theorem mapping_gives_sample :
    render (toRdfaLite (s "https://schema.org/") microdataSample) = render rdfaSample := by
  decide +kernel

/-- "The RDFa Lite version of the markup looks almost isomorphic to the Microdata version": both
    give the same triples. -/
theorem same_triples : extract rdfaLite rdfaSample = extract microdata microdataSample := by
  decide +kernel

/-- The sample describes 5 nodes (Product, AggregateRating, AggregateOffer, two Offers) with 19
    triples, among them the Product typing and the rating value "87". -/
theorem sample_content :
    (extract rdfaLite rdfaSample).length = 19 ∧
    (⟨0, s "rdf:type", .iri (s "https://schema.org/Product")⟩ : RTriple) ∈ extract rdfaLite rdfaSample ∧
    (⟨1, s "https://schema.org/ratingValue", .lit (s "87")⟩ : RTriple) ∈ extract rdfaLite rdfaSample ∧
    ((extract rdfaLite rdfaSample).filter (fun t => t.p == s "rdf:type")).length = 5 := by
  decide +kernel

end RdfaLite
end Owl2Verify.SemWeb.Full.SchemaOrg
