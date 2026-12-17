/-!
  LeanSemanticWeb.Specs.Grddl.Basic

  Gleaning Resource Descriptions from Dialects of Languages (GRDDL), W3C Recommendation
  11 September 2007: the building blocks the normative rules talk about.

  * IRIs, RDF terms, triples and graphs ([RDFC04]) and the RDF merge ([RDF-MT], used by the
    rule `#rule_merge`), with graph isomorphism for comparing results.
  * The space-separated-token definition of Section 2 (`#stok`).
  * A small model of the XPath 1.0 data model ([XPATH] 5.1 root node, element nodes with
    namespace name and local name, attribute nodes, text nodes).
  * IRI resolution ([RFC3986] 5.2) as a PARAMETER (`Resolver`), and the base-IRI layering of
    [RFC3986] 5.1 used by the "Base IRI considerations" appendix (`DocEntity`).
  * Base IRI of each element following [XMLBASE] (`xml:base`), and the XHTML `base` element
    ([HTML4] 12.4) for XHTML documents.

  The module imports nothing from the rest of `LeanSemanticWeb`; everything is defined locally.
-/

namespace LeanSemanticWeb.Specs.Grddl

/-! ## IRIs and namespace constants -/

/-- An IRI ([RFC3987]); the document uses "URI" and "IRI" interchangeably in informal text.
IRIs and IRI references are both strings here. -/
abbrev IRI := String

/-- Section 2 / 9: the GRDDL namespace `http://www.w3.org/2003/g/data-view#`. -/
def dataViewNs : IRI := "http://www.w3.org/2003/g/data-view#"

/-- Section 4: the GRDDL metadata profile `http://www.w3.org/2003/g/data-view` (no `#`). -/
def dataViewProfile : IRI := "http://www.w3.org/2003/g/data-view"

/-- The XHTML namespace `http://www.w3.org/1999/xhtml` (Section 4). -/
def xhtmlNs : IRI := "http://www.w3.org/1999/xhtml"

/-- The RDF namespace `http://www.w3.org/1999/02/22-rdf-syntax-ns#` (Section 3, rule
`#rule_rdfxbase`). -/
def rdfNs : IRI := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"

/-- The XML namespace (for `xml:base`, [XMLBASE]). -/
def xmlNs : IRI := "http://www.w3.org/XML/1998/namespace"

/-! ## RDF terms, triples, graphs -/

/-- An RDF term ([RDFC04]): IRI, blank node (numbered), plain literal with language tag
(empty = none), typed literal. -/
inductive Term where
  | iri (i : IRI)
  | bnode (n : Nat)
  | plain (lex : String) (lang : String)
  | typed (lex : String) (dt : IRI)
  deriving DecidableEq, Repr

/-- An RDF triple ([RDFC04] 6.1). (Subjects are IRIs or blank nodes, predicates IRIs; the
restriction is the predicate `Triple.WellFormed`.) -/
structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr

/-- [RDFC04]: subject IRI or blank node, predicate IRI. -/
def Triple.WellFormed (t : Triple) : Prop :=
  (match t.s with | .iri _ => True | .bnode _ => True | _ => False) ∧
  (match t.p with | .iri _ => True | _ => False)

/-- "RDFGraph: a set of RDF triples" (Section 9, [RDFC04]). A list read as a set: order and
repetition do not matter (`Graph.SetEq`). -/
abbrev Graph := List Triple

/-- Two lists denote the same set of triples. -/
def Graph.SetEq (g h : Graph) : Bool := g.all (· ∈ h) && h.all (· ∈ g)

/-- Blank node numbers of a term. -/
def Term.bnodes : Term → List Nat
  | .bnode n => [n]
  | _ => []

/-- Blank node numbers of a graph. -/
def Graph.bnodes (g : Graph) : List Nat :=
  g.flatMap fun t => t.s.bnodes ++ t.p.bnodes ++ t.o.bnodes

/-- Rename blank nodes of a term. -/
def Term.rename (f : Nat → Nat) : Term → Term
  | .bnode n => .bnode (f n)
  | t => t

/-- Rename blank nodes of a triple. -/
def Triple.rename (f : Nat → Nat) (t : Triple) : Triple :=
  ⟨t.s.rename f, t.p.rename f, t.o.rename f⟩

/-- Rename blank nodes of a graph. -/
def Graph.rename (f : Nat → Nat) (g : Graph) : Graph := g.map (Triple.rename f)

/-- `f` is injective on the list `l` (decidable). -/
def InjOn (f : Nat → Nat) (l : List Nat) : Bool :=
  l.all fun a => l.all fun b => f a != f b || a == b

/-- Graph isomorphism witnessed by a blank-node renaming `f` ([RDFC04] 6.3): `f` is injective
on the blank nodes of `g` and maps `g` onto `h` as sets. -/
def IsoBy (f : Nat → Nat) (g h : Graph) : Bool :=
  InjOn f g.bnodes && Graph.SetEq (g.rename f) h

/-- [RDFC04] 6.3 graph equivalence (isomorphism). -/
def Iso (g h : Graph) : Prop := ∃ f, IsoBy f g h = true

/-- Largest blank-node number plus one (0 for a ground graph). -/
def Graph.fresh (g : Graph) : Nat := g.bnodes.foldl (fun m n => max m (n + 1)) 0

/-- The merge of [RDF-MT] (Section 0.3 of RDF Semantics, referenced by `#rule_merge`): "the
union of the graphs after standardizing apart their blank nodes". Standardising apart is done
by shifting the blank nodes of `G` above those of `F`. -/
def merge (F G : Graph) : Graph := F ++ G.rename (· + F.fresh)

/-- Merge of a non-empty family, left to right. -/
def mergeAll : List Graph → Graph
  | [] => []
  | g :: gs => gs.foldl merge g

/-- A ground graph (no blank nodes). -/
def Graph.Ground (g : Graph) : Prop := g.bnodes = []

theorem Term.rename_of_bnodes_nil (f : Nat → Nat) (t : Term) (h : t.bnodes = []) :
    t.rename f = t := by
  cases t <;> simp_all [Term.bnodes, Term.rename]

/-- The merge with a ground graph is the plain union (no renaming happens). -/
theorem merge_ground (F G : Graph) (h : G.Ground) : merge F G = F ++ G := by
  unfold merge Graph.rename
  congr 1
  induction G with
  | nil => rfl
  | cons t ts ih =>
    simp only [Graph.Ground, Graph.bnodes, List.flatMap_cons, List.append_eq_nil_iff] at h
    obtain ⟨⟨⟨hs, hp⟩, ho⟩, hts⟩ := h
    simp only [List.map_cons, Triple.rename, Term.rename_of_bnodes_nil _ _ hs,
      Term.rename_of_bnodes_nil _ _ hp, Term.rename_of_bnodes_nil _ _ ho]
    rw [ih (by simpa [Graph.Ground, Graph.bnodes] using hts)]

/-- Every triple of `F` is in the merge. -/
theorem merge_left (F G : Graph) (t : Triple) (h : t ∈ F) : t ∈ merge F G := by
  simp [merge, h]

/-- Every triple of `G`, renamed, is in the merge. -/
theorem merge_right (F G : Graph) (t : Triple) (h : t ∈ G) :
    t.rename (· + F.fresh) ∈ merge F G := by
  simp only [merge, Graph.rename, List.mem_append, List.mem_map]
  exact Or.inr ⟨t, h, rfl⟩

/-! ## Section 2, `#stok`: space-separated tokens -/

/-- "the whitespace characters #x9, #xA, #xD or #x20" (Section 2). -/
def isWs (c : Char) : Bool := c == '\t' || c == '\n' || c == '\r' || c == ' '

/-- Token scanner; `acc` is the current token, reversed. -/
def tokensAux : List Char → List Char → List (List Char)
  | [], acc => if acc = [] then [] else [acc.reverse]
  | c :: cs, acc =>
    if isWs c then (if acc = [] then tokensAux cs [] else acc.reverse :: tokensAux cs [])
    else tokensAux cs (c :: acc)

/-- Section 2 (`#stok`): "Space-separated tokens are the maximal non-empty subsequences not
containing the whitespace characters #x9, #xA, #xD or #x20." -/
def spaceTokens (s : String) : List String := (tokensAux s.toList []).map String.ofList

theorem tokensAux_spec (l acc : List Char) (hacc : ∀ c ∈ acc, isWs c = false) :
    ∀ t ∈ tokensAux l acc, t ≠ [] ∧ ∀ c ∈ t, isWs c = false := by
  induction l generalizing acc with
  | nil =>
    intro t ht
    simp only [tokensAux] at ht
    split at ht
    · simp at ht
    · simp only [List.mem_singleton] at ht
      subst ht
      refine ⟨by simpa using ‹¬acc = []›, ?_⟩
      intro c hc
      exact hacc c (List.mem_reverse.mp hc)
  | cons c cs ih =>
    intro t ht
    simp only [tokensAux] at ht
    split at ht
    · split at ht
      · exact ih [] (by simp) t ht
      · simp only [List.mem_cons] at ht
        rcases ht with ht | ht
        · subst ht
          refine ⟨by simpa using ‹¬acc = []›, ?_⟩
          intro c hc
          exact hacc c (List.mem_reverse.mp hc)
        · exact ih [] (by simp) t ht
    · apply ih (c :: acc) _ t ht
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with hd | hd
      · subst hd; simpa using ‹¬isWs d = true›
      · exact hacc d hd

/-- `#stok`: every token is non-empty and contains none of the four whitespace characters. -/
theorem spaceTokens_spec (s : String) :
    ∀ t ∈ tokensAux s.toList [], t ≠ [] ∧ ∀ c ∈ t, isWs c = false :=
  tokensAux_spec _ [] (by simp)

/-! ## XPath data model (a model of [XPATH] 5) -/

/-- An expanded name: namespace name (`""` = no namespace) and local name. -/
structure QName where
  ns : IRI
  lname : String
  deriving DecidableEq, Repr

/-- An attribute node: expanded name and string value. -/
structure Attr where
  name : QName
  value : String
  deriving DecidableEq, Repr

/-- Element and text nodes of the XPath data model. (Comments, processing instructions and
namespace nodes are not modelled: no GRDDL rule reads them.) -/
inductive Node where
  | elem (name : QName) (attrs : List Attr) (children : List Node)
  | text (s : String)
  deriving Repr

/-- Value of the attribute with the given expanded name, if any. -/
def attrValue (as : List Attr) (q : QName) : Option String :=
  (as.find? (·.name == q)).map (·.value)

/-! ## Base IRIs: [RFC3986] 5.1 and 5.2 as parameters -/

/-- [RFC3986] 5.2 "Relative Resolution" of an IRI reference against a base IRI: a PARAMETER
(the document delegates it to RFC 3986 / RFC 3987). `resolve base ref` is the absolute form
of `ref` with respect to `base`. -/
structure Resolver where
  resolve : IRI → String → IRI

/-- Property of RFC 3986 5.2 that the document relies on: an absolute IRI resolves to itself.
`absolute` is the caller's notion of absolute IRI (also a parameter). -/
def Resolver.FixesAbsolute (r : Resolver) (absolute : String → Bool) : Prop :=
  ∀ b ref, absolute ref = true → r.resolve b ref = ref

/-- The information the "Base IRI considerations" appendix ([RFC3986] 5.1) uses outside the
content of the document: (5.1.2) base IRI of an encapsulating entity, (5.1.3) the URIs used
to retrieve the entity, in request order (the last one is used after redirects), (5.1.4) an
application default. -/
structure DocEntity where
  encapsulating : Option IRI := none
  retrieval : List IRI := []
  appDefault : Option IRI := none
  deriving DecidableEq, Repr

/-- Appendix, "The base IRI in a processing pipeline" and RFC 3986 5.1.2 to 5.1.4, in that
order: encapsulating entity, else "the last URI used (i.e., the URI that resulted in the
actual retrieval of the representation)", else the application default. -/
def DocEntity.base (e : DocEntity) : Option IRI :=
  match e.encapsulating with
  | some b => some b
  | none =>
    match e.retrieval.getLast? with
    | some b => some b
    | none => e.appDefault

/-- Appendix, "GRDDL aware agents": "some GRDDL aware agents may treat this possibility
[an application default base] as an error". `strict = true` refuses the 5.1.4 default. -/
def DocEntity.baseStrict (e : DocEntity) (strict : Bool) : Option IRI :=
  match e.encapsulating with
  | some b => some b
  | none =>
    match e.retrieval.getLast? with
    | some b => some b
    | none => if strict then none else e.appDefault

/-- An XML document as given to GRDDL: its XPath root node (represented by the root
element's name, attributes and children; [XPATH] 5.1 "The root node ... has the document
element as a child") and the entity information needed for its base IRI. -/
structure Doc where
  name : QName
  attrs : List Attr
  children : List Node
  entity : DocEntity := {}
  deriving Repr

/-- The root element of the document as a node. -/
def Doc.rootElem (d : Doc) : Node := .elem d.name d.attrs d.children

/-- Base IRI of the document entity, the starting point of [XMLBASE]; `""` when there is
none (the agent's choice to treat that as an error is `DocEntity.baseStrict`). -/
def Doc.entityBase (d : Doc) : IRI := d.entity.base.getD ""

/-- [XMLBASE] 4.2: the base IRI of an element is the `xml:base` attribute resolved against the
base IRI of its parent, or the parent's base IRI. -/
def xmlBaseStep (r : Resolver) (parent : IRI) (as : List Attr) : IRI :=
  match attrValue as ⟨xmlNs, "base"⟩ with
  | some v => r.resolve parent v
  | none => parent

/-- Is this the XHTML element with the given local name? -/
def isXhtml (q : QName) (l : String) : Bool := q.ns == xhtmlNs && q.lname == l

/-- "an XHTML document (that is, an XML document whose root element has a local name of html
and a namespace name of http://www.w3.org/1999/xhtml)" (Section 4, rule
`#rule_metadata_profile_name`). -/
def Doc.IsXhtml (d : Doc) : Bool := isXhtml d.name "html"

/-- Child elements of a list of nodes, as (name, attributes, children). -/
def childElems : List Node → List (QName × List Attr × List Node)
  | [] => []
  | .elem q as cs :: rest => (q, as, cs) :: childElems rest
  | .text _ :: rest => childElems rest

/-- The `href` of the first `base` element child of the `head` element, if any ([HTML4]
12.4.1; Appendix "The Base IRI of an XHTML Family document"). -/
def Doc.htmlBaseHref (d : Doc) : Option String :=
  let heads := (childElems d.children).filter fun (q, _, _) => isXhtml q "head"
  let bases := heads.flatMap fun (_, _, cs) =>
    (childElems cs).filter fun (q, _, _) => isXhtml q "base"
  match bases.head? with
  | some (_, as, _) => attrValue as ⟨"", "href"⟩
  | none => none

/-- The base IRI from which the root element's base is computed: for an XHTML document with a
`base` element, its `href` (resolved against the entity base; RFC 3986 5.1.1, "Base URI
embedded in content"); otherwise the entity base (5.1.2 to 5.1.4). -/
def Doc.contentBase (r : Resolver) (d : Doc) : IRI :=
  match (if d.IsXhtml then d.htmlBaseHref else none) with
  | some h => r.resolve d.entityBase h
  | none => d.entityBase

/-- The base IRI of the root element `E` ([XMLBASE]; `xml:base` on the root applies). This is
"the base IRI of the source document" used for parsing a GRDDL transformation's output
(Section 2 and the appendix: "the encapsulating entity of this serialization is the root
element of the input document"). -/
def Doc.rootBase (r : Resolver) (d : Doc) : IRI := xmlBaseStep r (d.contentBase r) d.attrs

/-- An element node together with its base IRI. -/
structure ElemInfo where
  name : QName
  attrs : List Attr
  children : List Node
  base : IRI

mutual
/-- All elements of a subtree in document order, each with its [XMLBASE] base IRI; `b` is the
base IRI of the parent. -/
def walk (r : Resolver) (b : IRI) : Node → List ElemInfo
  | .text _ => []
  | .elem q as cs =>
    let b' := xmlBaseStep r b as
    ⟨q, as, cs, b'⟩ :: walkList r b' cs
/-- `walk` over a list of siblings. -/
def walkList (r : Resolver) (b : IRI) : List Node → List ElemInfo
  | [] => []
  | n :: ns => walk r b n ++ walkList r b ns
end

/-- Every element of the document (the root element first), with its base IRI. These are the
descendant elements of the XPath root node. -/
def Doc.elements (r : Resolver) (d : Doc) : List ElemInfo := walk r (d.contentBase r) d.rootElem

/-- The base IRI of the root element is the one `Doc.elements` assigns to it. -/
theorem Doc.elements_head (r : Resolver) (d : Doc) :
    (d.elements r).head? = some ⟨d.name, d.attrs, d.children, d.rootBase r⟩ := by
  simp [Doc.elements, Doc.rootElem, walk, Doc.rootBase]

mutual
/-- String-value of a node ([XPATH] 5.2: concatenation of the descendant text nodes). -/
def textOfNode : Node → String
  | .text s => s
  | .elem _ _ cs => textOf cs
/-- String-value of a list of nodes. -/
def textOf : List Node → String
  | [] => ""
  | n :: rest => textOfNode n ++ textOf rest
end

end LeanSemanticWeb.Specs.Grddl
