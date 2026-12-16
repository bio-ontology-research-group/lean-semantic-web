import Owl2Verify.SemWeb.Full.Rdfa.Html
import Owl2Verify.SemWeb.Full.Rdfa.Expansion
/-!
  Owl2Verify.SemWeb.Full.Rdfa.Gaps

  RDFa Core 1.1 and HTML+RDFa 1.1 items that the other parts left simplified or omitted:

  * §4.2 requirements on Host Languages (content model, namespace of the attributes);
  * §4.3 XML+RDFa documents: well-formedness of the serialisation over an XML 1.0 parser given as
    argument; the attributes in 'no namespace' (SHOULD);
  * §7 "the effect of following some other manner of processing must be the same";
  * §7.6 `rdfa:DocumentError` for documents the Host Language parser rejects;
  * §9 Note: caching of initial-context triples and embedding of well-known contexts;
  * §10.1.1 RDFa Vocabulary Entailment over the OWL 2 RDF-Based Semantics given as an argument,
    with the rule closure proved sound for any entailment relation that validates the six rules;
  * HTML+RDFa: the HTML5 language of a node with the document default (HTML5 pragma, HTTP
    `Content-Language`) as an argument; HTML5 parsing and the RDFa 1.0 processing rules as
    arguments.
-/

namespace Owl2Verify.SemWeb.Full.Rdfa

/-! ## §4.2 Host Language conformance -/

/-- A Host Language as far as §4.2 speaks about it: its elements and their content models (the
attributes allowed on each), the namespace in which it places the RDFa attributes (`none`: 'no
namespace'), and the Host parameters through which it provides the facilities of this
specification (`Host` bundles every facility the Sequence delegates). -/
structure HostLanguageSpec where
  elements : List Str
  contentModel : Str → List Str
  usesXmlNamespaces : Bool
  attrNamespace : Option IRI
  host : Host

/-- §4.2 "The required attributes defined in this specification MUST be included in the content
model of the Host Language", with the Note: "there is no requirement that attributes such as @href
and @src are used in a conforming Host Language. Nor is there any requirement that all required
attributes are incorporated into the content model of all elements." -/
def requiredAttrNames : List Str :=
  rdfaAttrNames.filter fun n => n != cs% "href" && n != cs% "src"

def HostLanguageSpec.contentModelOK (L : HostLanguageSpec) : Bool :=
  requiredAttrNames.all fun a => L.elements.any fun e => (L.contentModel e).contains a

/-- §4.2 "If the Host Language uses XML Namespaces, the attributes in this specification SHOULD be
defined in 'no namespace'". -/
def HostLanguageSpec.attrsNoNamespace (L : HostLanguageSpec) : Bool :=
  !L.usesXmlNamespaces || L.attrNamespace.isNone

/-- §4.2 "When a Host Language does not use the attributes in 'no namespace', they MUST be
referenced via the XHTML Namespace (http://www.w3.org/1999/xhtml)"; the processing side is
`normXhtmlAttrs` with `Host.xhtmlNamespaceAttrs`. -/
def HostLanguageSpec.attrNamespaceOK (L : HostLanguageSpec) : Bool :=
  match L.attrNamespace with
  | none => true
  | some ns => ns == xhtmlNamespace && L.host.xhtmlNamespaceAttrs

/-- §4.2 the MUST requirements together: "All of the facilities required in this specification
MUST be included in the Host Language" (a `Host` value), the content model, the namespace. -/
def HostLanguageSpec.conforms (L : HostLanguageSpec) : Bool :=
  L.contentModelOK && L.attrNamespaceOK

/-- A small host language with the RDFa attributes on `div` and `a`. -/
def demoHostLanguage (h : Host) : HostLanguageSpec where
  elements := [cs% "div", cs% "a"]
  contentModel := fun e => if e == cs% "div" then rdfaAttrNames else [cs% "href"]
  usesXmlNamespaces := true
  attrNamespace := none
  host := h

theorem demoHostLanguage_conforms (h : Host) :
    (demoHostLanguage h).conforms = true ∧ (demoHostLanguage h).attrsNoNamespace = true := by
  simp only [HostLanguageSpec.conforms, HostLanguageSpec.contentModelOK,
    HostLanguageSpec.attrNamespaceOK, HostLanguageSpec.attrsNoNamespace, demoHostLanguage]
  decide

/-- A host language whose only element admits `href` alone does not conform. -/
theorem missing_attrs_not_conforms (h : Host) :
    ({ demoHostLanguage h with elements := [cs% "a"] } : HostLanguageSpec).conforms = false := by
  have e : ({ demoHostLanguage h with elements := [cs% "a"] } : HostLanguageSpec).contentModelOK =
      false := by
    simp only [HostLanguageSpec.contentModelOK, demoHostLanguage]; decide
  simp [HostLanguageSpec.conforms, e]

/-! ## §4.3 XML+RDFa documents -/

/-- §4.3 "The document MUST be well-formed as defined in [XML10-4e]": the serialisation is
accepted by an XML 1.0 parser (argument `parseXml`, which returns the document tree or the
well-formedness errors), and the tree satisfies the constraints checked by `xmlWfNode`. -/
def xmlRdfaWellFormed (h : Host) (parseXml : Str → Except Str Node) (text : Str) : Bool :=
  match parseXml text with
  | .ok root => (xmlWfNode h root).isEmpty
  | .error _ => false

/-- The local part of a qualified attribute name and whether it has a prefix. -/
def qnameLocal (n : Str) : Option Str × Str :=
  match splitFirstColon n with
  | some (p, l) => (some p, l)
  | none => (none, n)

mutual
/-- §4.3 "The document SHOULD use the attributes defined in this specification in 'no namespace'":
no RDFa attribute is written with a namespace prefix (`xml:` attributes are not RDFa attributes). -/
def attrsInNoNamespace : Node → Bool
  | .text _ => true
  | .element _ as cs =>
    as.all (fun kv => match qnameLocal kv.1 with
      | (some p, l) => p == cs% "xmlns" || p == cs% "xml" || !rdfaAttrNames.contains l
      | (none, _) => true) && attrsInNoNamespaceList cs
def attrsInNoNamespaceList : List Node → Bool
  | [] => true
  | n :: ns => attrsInNoNamespace n && attrsInNoNamespaceList ns
end

theorem attrs_no_namespace_example :
    attrsInNoNamespace (.element (cs% "myml:myElement") [(cs% "property", cs% "license")] []) = true ∧
    attrsInNoNamespace (.element (cs% "e") [(cs% "x:property", cs% "license")] []) = false := by
  decide

/-! ## §7 Other processing orders -/

/-- Renaming of blank nodes in a triple. -/
def Resource.renameB (f : BNode → BNode) : Resource → Resource
  | .iri i => .iri i
  | .bnode b => .bnode (f b)

def Term.renameB (f : BNode → BNode) : Term → Term
  | .res r => .res (r.renameB f)
  | .lit l => .lit l

def Triple.renameB (f : BNode → BNode) (t : Triple) : Triple :=
  ⟨t.s.renameB f, t.p.renameB f, t.o.renameB f⟩

/-- Two graphs are the same up to the names of blank nodes: a bijective renaming maps one onto the
other (as sets). -/
def GraphEquiv (g1 g2 : Graph) : Prop :=
  ∃ f g : BNode → BNode, (∀ b, g (f b) = b) ∧ (∀ b, f (g b) = b) ∧
    (∀ t ∈ g1, t.renameB f ∈ g2) ∧ (∀ t ∈ g2, t.renameB g ∈ g1)

/-- §7 "Processing need not follow the DOM traversal technique outlined here, although the effect
of following some other manner of processing must be the same as if the processing outlined here
were followed": a processor `proc` conforms when it yields the output graph of the Sequence (up to
blank node names) for every host, base, document and reading. -/
def SameEffect (proc : Host → IRI → Node → Options → Graph) : Prop :=
  ∀ h base root o, GraphEquiv (proc h base root o) (outputGraph h base root o)

theorem GraphEquiv.refl (g : Graph) : GraphEquiv g g := by
  refine ⟨id, id, fun _ => rfl, fun _ => rfl, ?_, ?_⟩ <;>
  · intro t ht
    have : t.renameB id = t := by
      cases t with
      | mk s p o =>
        cases s <;> cases p <;> cases o <;>
          (try rename_i r; try cases r) <;> rfl
    rw [this]; exact ht

/-- The Sequence itself has the same effect. -/
theorem outputGraph_sameEffect : SameEffect (fun h b r o => outputGraph h b r o) :=
  fun _ _ _ _ => GraphEquiv.refl _

/-! ## §7.6 Documents the Host Language parser rejects -/

/-- §7.6 "A rdfa:DocumentError MUST be generated when the document fails to be fully processed as a
result of non-conformant Host Language markup": the Host Language parser (argument `parse`, of
another specification: XML 1.0, HTML5) either yields the tree, which is processed (where
`Host.documentErrors` reports tree-level problems), or rejects the text, and then the processor
graph holds a `rdfa:DocumentError`. -/
def processText (h : Host) (parse : Str → Except Str Node) (base : IRI) (text : Str)
    (o : Options := {}) : Result :=
  match parse text with
  | .ok root => process h base root o
  | .error e => { output := [], messages := [⟨.DocumentError, e, text⟩], bnodesUsed := 0 }

theorem processText_error (h : Host) (base : IRI) (text e : Str) (o : Options) :
    ((processText h (fun _ => .error e) base text o).processorGraph).contains
      ⟨.bnode (.gen 0), .iri rdfType, .res (.iri PGClass.DocumentError.iri)⟩ = true := by
  simp [processText, Result.processorGraph, processorGraphFrom]

/-! ## §9 Note: caching and embedding of initial contexts -/

/-- A loader of initial-context documents: contexts embedded in the implementation, a cache of
retrieved graphs, and a count of dereferences (the observable cost of not caching). -/
structure ContextLoader where
  embedded : List (IRI × Graph)
  cache : List (IRI × Graph) := []
  fetches : Nat := 0

/-- Load the triples of an initial context: embedded first, then the cache, otherwise dereference
(argument `deref`, HTTP) and store the result in the cache. -/
def ContextLoader.load (L : ContextLoader) (deref : IRI → Option Graph) (i : IRI) :
    Option Graph × ContextLoader :=
  match L.embedded.lookup i with
  | some g => (some g, L)
  | none =>
    match L.cache.lookup i with
    | some g => (some g, L)
    | none =>
      match deref i with
      | some g => (some g, { L with cache := (i, g) :: L.cache, fetches := L.fetches + 1 })
      | none => (none, { L with fetches := L.fetches + 1 })

/-- §9 Note "Caching of the relevant triples retrieved via this mechanism is RECOMMENDED": once an
IRI has been loaded successfully, loading it again dereferences nothing. -/
def ContextLoader.Caches (load : ContextLoader → IRI → Option Graph × ContextLoader) : Prop :=
  ∀ L i g L', load L i = (some g, L') → (load L' i).2.fetches = L'.fetches ∧ (load L' i).1 = some g

theorem ContextLoader.load_caches (deref : IRI → Option Graph) :
    ContextLoader.Caches (fun L i => L.load deref i) := by
  intro L i g L' h
  simp only [ContextLoader.load] at h ⊢
  cases he : L.embedded.lookup i with
  | some g0 =>
    rw [he] at h; simp only [Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [he]
  | none =>
    rw [he] at h
    cases hc : L.cache.lookup i with
    | some g0 =>
      rw [hc] at h; simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [he, hc]
    | none =>
      rw [hc] at h
      cases hd : deref i with
      | some g0 =>
        rw [hd] at h; simp only [Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [he]
      | none => rw [hd] at h; simp at h

/-- The well-known, stable initial contexts of the RDFa family. -/
def wellKnownContexts : List IRI :=
  [cs% "http://www.w3.org/2011/rdfa-context/rdfa-1.1",
   cs% "http://www.w3.org/2011/rdfa-context/xhtml-rdfa-1.1",
   cs% "http://www.w3.org/2011/rdfa-context/html-rdfa-1.1"]

/-- §9 Note "Embedding definitions for well known, stable RDFa Initial Contexts in the
implementation is RECOMMENDED". -/
def ContextLoader.EmbedsWellKnown (L : ContextLoader) : Bool :=
  wellKnownContexts.all fun i => (L.embedded.lookup i).isSome

/-- A loader embedding the three contexts never dereferences them. -/
theorem embedded_no_fetch (L : ContextLoader) (h : L.EmbedsWellKnown = true) (deref : IRI → Option Graph)
    (i : IRI) (hi : i ∈ wellKnownContexts) : (L.load deref i).2.fetches = L.fetches := by
  simp only [ContextLoader.EmbedsWellKnown, List.all_eq_true] at h
  have := h i hi
  cases he : L.embedded.lookup i with
  | none => rw [he] at this; simp at this
  | some g => simp [ContextLoader.load, he]

/-! ## §10.1.1 RDFa Vocabulary Entailment over the OWL 2 RDF-Based Semantics -/

def owlNS : IRI := cs% "http://www.w3.org/2002/07/owl#"
def rdfsNS : IRI := cs% "http://www.w3.org/2000/01/rdf-schema#"

/-- The five terms of §10.1.1. -/
def rdfaEntailmentTerms : List IRI :=
  [rdfType, rdfsSubClassOf, rdfsSubPropertyOf, owlEquivalentClass, owlEquivalentProperty]

/-- §10.1.1 "RDFa used a very restricted subset of the OWL vocabulary ... uses the following
terms": the triples of a graph that use RDF Schema or OWL vocabulary as predicate other than the
five terms are left out. -/
def restrictToRdfaVocab (g : Graph) : Graph :=
  g.filter fun t => match t.p with
    | .iri p => rdfaEntailmentTerms.contains p ||
        !(owlNS.isPrefixOf p || rdfsNS.isPrefixOf p)
    | .bnode _ => true

/-- §10.1.1 Note "RDFa Vocabulary Entailment considers only the entailment on individuals (i.e., not
on the relationships that can be deduced on the properties or the classes themselves)". -/
def isIndividualTriple (t : Triple) : Bool :=
  match t.p with
  | .iri p => !(p == rdfsSubClassOf || p == rdfsSubPropertyOf || p == owlEquivalentClass ||
      p == owlEquivalentProperty)
  | .bnode _ => true

/-- §10.1.1 RDFa Vocabulary Entailment: `E` is entailment under the OWL 2 RDF-Based Semantics
([OWL2-RDF-BASED-SEMANTICS], another specification, an argument here); the RDFa regime is `E` on
the graph restricted to the five terms, limited to triples about individuals. -/
def RdfaVocabEntails (E : Graph → Triple → Prop) (g : Graph) (t : Triple) : Prop :=
  E (restrictToRdfaVocab g) t ∧ isIndividualTriple t = true

/-- The properties of an entailment relation used below: it contains the graph, it is closed
under adding entailed triples, and it validates the six rules the Note names (for the RDF-Based
Semantics this is OWL 2 Profiles Theorem PR1). -/
structure EntailmentLaws (E : Graph → Triple → Prop) : Prop where
  refl : ∀ g t, t ∈ g → E g t
  cut : ∀ g g' t, (∀ u ∈ g', E g u) → E g' t → E g t
  rules : ∀ g r ax t, r ∈ allRules → ax ∈ g → t ∈ applyRule g r ax → E g t

theorem mem_addNew_or (T new : Graph) (t : Triple) (h : t ∈ addNew T new) : t ∈ T ∨ t ∈ new := by
  unfold addNew at h
  have key : ∀ (l : Graph) (acc : Graph), t ∈ l.foldl (fun acc t => if acc.contains t then acc else acc ++ [t]) acc →
      t ∈ acc ∨ t ∈ l := by
    intro l
    induction l with
    | nil => intro acc h; exact Or.inl h
    | cons x xs ih =>
      intro acc h
      simp only [List.foldl_cons] at h
      rcases ih _ h with h1 | h1
      · split at h1
        · exact Or.inl h1
        · rw [List.mem_append, List.mem_singleton] at h1
          rcases h1 with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (h1 ▸ List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h1)
  exact key new T h

/-- Every triple of the rule closure (the six rules of §10.1.1) is entailed by the graph under any
entailment relation with `EntailmentLaws`: the closure is sound for the RDF-Based Semantics. -/
theorem closure_sound (E : Graph → Triple → Prop) (hE : EntailmentLaws E) :
    ∀ (n : Nat) (g : Graph) (t : Triple), t ∈ closure allRules n g → E g t := by
  intro n
  induction n with
  | zero => intro g t h; exact hE.refl g t h
  | succ n ih =>
    intro g t h
    simp only [closure] at h
    split at h
    · exact hE.refl g t h
    · have hstep : ∀ u ∈ addNew g (ruleRound allRules g), E g u := by
        intro u hu
        rcases mem_addNew_or _ _ _ hu with hu | hu
        · exact hE.refl g u hu
        · simp only [ruleRound, List.mem_flatMap] at hu
          obtain ⟨ax, hax, r, hr, hu⟩ := hu
          exact hE.rules g r ax u hr hax hu
      exact hE.cut _ _ _ hstep (ih _ t h)

/-! ## HTML+RDFa 3.1: the language of a node -/

/-- Put a default language on the root element unless the root already states one. -/
def withDefaultLanguage (lang : Option Str) : Node → Node
  | .element n as cs =>
    match lang with
    | some l => if as.has (cs% "lang") || as.has (cs% "xml:lang") then .element n as cs
                else .element n (as ++ [(cs% "lang", l)]) cs
    | none => .element n as cs
  | .text s => .text s

/-- HTML+RDFa §3.3 "RDFa processors MUST use the mechanism described in The lang and xml:lang
attributes section of the [html5] specification to determine the language of a node": `@xml:lang`,
then `@lang`, inherited from the ancestors (`htmlLanguage` with the Sequence), and for a node with
no such ancestor the document's default language, which HTML5 takes from the pragma-set default
language and the `Content-Language` HTTP header. That default is computed by HTML5 and HTTP
(argument `docLanguage`, from the document and the response headers). -/
def processHtmlLang (h : Host) (docLanguage : Node → Option Str) (docIRI : IRI) (root : Node)
    (o : Options := {}) : Result :=
  processHtml h docIRI (withDefaultLanguage (docLanguage root) root) o

/-! ## HTML+RDFa 2: HTML5 parsing; XHTML+RDFa 1.0 -/

/-- HTML+RDFa §2: documents are parsed by the HTML5 parsing algorithm (argument `parse5`, another
specification; it never fails, it recovers from errors and inserts implied elements), and the
result is processed. -/
def processHtmlText (h : Host) (parse5 : Str → Node) (docIRI : IRI) (text : Str)
    (o : Options := {}) : Result :=
  processHtml h docIRI (parse5 text) o

/-- HTML+RDFa §3.1: the processing rules chosen by `selectRuleSet`; for `XHTML1+RDFa 1.0` they are
those of "RDFa in XHTML: Syntax and Processing" (2008), another specification given as the argument
`rdfa10`; the other rule sets are the RDFa 1.1 hosts of this translation. -/
def processByRuleSet (ic : InitialContextData) (rdfa10 : IRI → Node → Graph) (rs : RuleSet)
    (docIRI : IRI) (root : Node) (o : Options := {}) : Graph :=
  match rs with
  | .xhtml1Rdfa10 => rdfa10 docIRI root
  | rs => (processHtml (hostOfRuleSet ic rs) docIRI root o).output

end Owl2Verify.SemWeb.Full.Rdfa
