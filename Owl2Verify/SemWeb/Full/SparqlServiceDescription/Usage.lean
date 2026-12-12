import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Core

namespace Owl2Verify.SemWeb.Full.SparqlServiceDescription

set_option maxRecDepth 100000

/-! ## 3 (reading the vocabulary): RDFS rules for domain, range, subClassOf, subPropertyOf

The vocabulary only has meaning through RDFS (and, for the two inverse-functional properties,
OWL).  The document defers to those specifications, so the rules below are a LOCAL, minimal
copy of the RDFS entailment rules that matter here (`rdfs2`, `rdfs3`, `rdfs5`, `rdfs7`,
`rdfs9`, `rdfs11` of RDF 1.1 Semantics, Table 7).  Modelling note: these are the rules, not the
model theory; the delegated specification is RDF Semantics. -/

/-- Conclusions of one RDFS rule application to the premises `t1` (a schema triple) and `t2`. -/
def ruleOut (t1 t2 : Triple) : List Triple :=
  -- rdfs2: (p domain c), (x p y)  gives  (x type c)
  (if t1.p == .rdfs "domain" && t1.s == .iri t2.p then [⟨t2.s, rdfType, t1.o⟩] else []) ++
  -- rdfs3: (p range c), (x p y)  gives  (y type c)   (y not a literal)
  (if t1.p == .rdfs "range" && t1.s == .iri t2.p && !t2.o.isLit then [⟨t2.o, rdfType, t1.o⟩] else []) ++
  -- rdfs5: subPropertyOf is transitive
  (if t1.p == .rdfs "subPropertyOf" && t2.p == .rdfs "subPropertyOf" && t1.o == t2.s
    then [⟨t1.s, .rdfs "subPropertyOf", t2.o⟩] else []) ++
  -- rdfs7: (p subPropertyOf q), (x p y)  gives  (x q y)
  (match t1.o with
    | .iri q => if t1.p == .rdfs "subPropertyOf" && t1.s == .iri t2.p then [⟨t2.s, q, t2.o⟩] else []
    | _ => []) ++
  -- rdfs9: (c subClassOf d), (x type c)  gives  (x type d)
  (if t1.p == .rdfs "subClassOf" && t2.p == rdfType && t2.o == t1.s then [⟨t2.s, rdfType, t1.o⟩] else []) ++
  -- rdfs11: subClassOf is transitive
  (if t1.p == .rdfs "subClassOf" && t2.p == .rdfs "subClassOf" && t1.o == t2.s
    then [⟨t1.s, .rdfs "subClassOf", t2.o⟩] else [])

/-- Semantic derivability: the least set containing `g` and closed under `ruleOut`. -/
inductive Derives (g : Graph) : Triple → Prop where
  | base {t : Triple} : t ∈ g → Derives g t
  | rule {t1 t2 t : Triple} : Derives g t1 → Derives g t2 → t ∈ ruleOut t1 t2 → Derives g t

/-- A resource is an instance of a class, by RDFS derivation from `g`. -/
def InstanceOf (g : Graph) (x : Term) (c : Iri) : Prop := Derives g ⟨x, rdfType, .iri c⟩

/-- Remove duplicates (performance only). -/
def dedup (l : Graph) : Graph := l.foldl (fun acc t => if acc.contains t then acc else t :: acc) []

/-- Schema predicates (first premise of each rule). -/
def isSchemaP (p : Iri) : Bool :=
  p == .rdfs "domain" || p == .rdfs "range" || p == .rdfs "subClassOf" || p == .rdfs "subPropertyOf"

/-- One round of rule application. -/
def stepG (g : Graph) : Graph :=
  dedup (g ++ g.flatMap (fun t1 => if isSchemaP t1.p then g.flatMap (fun t2 => ruleOut t1 t2) else []))

/-- Executable closure after `n` rounds.  Modelling note: `n = 3` rounds suffice for the
vocabulary's rule chains (a chain is at most: sub-property, domain/range, sub-class); `closure`
is proved sound for any `n` but not proved complete. -/
def closure : Nat → Graph → Graph
  | 0, g => g
  | n + 1, g => closure n (stepG g)

theorem mem_dedup {l : Graph} {t : Triple} : t ∈ dedup l → t ∈ l := by
  unfold dedup
  have h : ∀ (l : Graph) (acc : Graph), t ∈ l.foldl (fun acc t => if acc.contains t then acc else t :: acc) acc →
      t ∈ acc ∨ t ∈ l := by
    intro l
    induction l with
    | nil => intro acc h; exact Or.inl h
    | cons a l ih =>
      intro acc h
      simp only [List.foldl_cons] at h
      split at h
      · rcases ih _ h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases ih _ h with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact Or.inr (by simp [h])
          · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
  intro hm
  rcases h l [] hm with h | h
  · cases h
  · exact h

/-- `stepG` only adds derivable triples. -/
theorem stepG_sound {g0 g : Graph} (hg : ∀ t ∈ g, Derives g0 t) : ∀ t ∈ stepG g, Derives g0 t := by
  intro t ht
  unfold stepG at ht
  have ht := mem_dedup ht
  rcases List.mem_append.mp ht with h | h
  · exact hg t h
  · rw [List.mem_flatMap] at h
    obtain ⟨t1, h1, h⟩ := h
    split at h
    · rw [List.mem_flatMap] at h
      obtain ⟨t2, h2, h⟩ := h
      exact Derives.rule (hg t1 h1) (hg t2 h2) h
    · cases h

/-- Soundness of the executable closure with respect to derivability. -/
theorem closure_sound {g0 : Graph} : ∀ (n : Nat) (g : Graph), (∀ t ∈ g, Derives g0 t) →
    ∀ t ∈ closure n g, Derives g0 t := by
  intro n
  induction n with
  | zero => intro g hg; exact hg
  | succ n ih => intro g hg; exact ih _ (stepG_sound hg)

/-- Closure of a graph under a vocabulary. -/
def closureWith (voc g : Graph) : Graph := closure 3 (voc ++ g)

/-- Executable test "`x` is (derivably) an instance of `c`". -/
def instOf (voc g : Graph) (x : Term) (c : Iri) : Bool :=
  (closureWith voc g).contains ⟨x, rdfType, .iri c⟩

/-- `instOf` implies the semantic `InstanceOf` w.r.t. `voc ++ g`. -/
theorem instOf_sound {voc g : Graph} {x : Term} {c : Iri} (h : instOf voc g x c = true) :
    InstanceOf (voc ++ g) x c := by
  unfold instOf at h
  have := List.contains_iff_mem.mp h
  exact closure_sound 3 (voc ++ g) (fun t ht => Derives.base ht) _ this

/-! ## 3.2 to 3.4 Usage conditions stated in prose

The document states (besides domain/range) these conditions on descriptions: the object of
`sd:endpoint` is an IRI (3.2.1); `sd:endpoint` and `sd:defaultDataset` are inverse-functional
(3.2.1, 3.2.12); the object of `sd:name` is an IRI (3.2.18); a named-graph description reached by
`sd:namedGraph` MUST include `sd:name` (3.2.17); each named graph description in a
`sd:GraphCollection` MUST be linked with `sd:namedGraph` (3.3.8); the default graph of an
`sd:Dataset` MUST be linked with `sd:defaultGraph` (3.3.9); and 3.2.5 states that NO condition
relates entailment regimes and profiles.  Each is a Bool check over a graph `g` with a
vocabulary `voc`. -/

/-- Some triple with subject `s` and predicate `p` is in `g`. -/
def hasOut (g : Graph) (s : Term) (p : Iri) : Bool := g.any (fun t => t.s == s && t.p == p)

/-- 3.2.1 "The object of the sd:endpoint property is an IRI." -/
def endpointObjectsAreIris (g : Graph) : Bool :=
  g.all (fun t => t.p != .sd "endpoint" || t.o.isIri)

/-- 3.2.18 "The object of the sd:name property is an IRI." -/
def nameObjectsAreIris (g : Graph) : Bool :=
  g.all (fun t => t.p != .sd "name" || t.o.isIri)

/-- Syntactic test: no two syntactically distinct subjects share a `p`-object.  This is NOT a
requirement of the document: 3.2.1 and 3.2.12 only type `sd:endpoint` and `sd:defaultDataset` as
`owl:InverseFunctionalProperty`, whose meaning is that two such subjects denote the same resource
(`owl:sameAs`, see `ifpSameAs`), not that the description is in error (review NSPP-32).  Kept as
a helper to detect when that identification happens; it is no longer part of `usageOK`. -/
def inverseFunctional (g : Graph) (p : Iri) : Bool :=
  g.all (fun t1 => g.all (fun t2 => !(t1.p == p && t2.p == p && t1.o == t2.o) || t1.s == t2.s))

/-- 3.2.17 "The description of such a named graph MUST include the sd:name property"
(and MAY include `sd:graph`, which needs no check). -/
def namedGraphsHaveName (g : Graph) : Bool :=
  g.all (fun t => t.p != .sd "namedGraph" || hasOut g t.o (.sd "name"))

/-- 3.3.9 "The default graph of an sd:Dataset MUST be linked with the sd:defaultGraph
predicate": every derivable instance of `sd:Dataset` has an `sd:defaultGraph` triple. -/
def datasetsHaveDefaultGraph (voc g : Graph) : Bool :=
  (closureWith voc g).all (fun t =>
    !(t.p == rdfType && t.o == .iri (.sd "Dataset")) || hasOut g t.s (.sd "defaultGraph"))

/-- Membership of `x` in class `c` in a precomputed closure. -/
def typedIn (cl : Graph) (x : Term) (c : Iri) : Bool := cl.contains ⟨x, rdfType, .iri c⟩

/-- 3.3.8 "Each named graph description belonging to an sd:GraphCollection MUST be linked with
the sd:namedGraph predicate".  Simplified reading: a non-`rdf:type` triple from a derivable
`sd:GraphCollection` to a derivable `sd:NamedGraph` has the predicate `sd:namedGraph`.
(`cl` is the closure of vocabulary and graph.) -/
def namedGraphsLinked (cl g : Graph) : Bool :=
  g.all (fun t =>
    !(t.p != rdfType && t.p != .sd "namedGraph" && typedIn cl t.s (.sd "GraphCollection")
        && typedIn cl t.o (.sd "NamedGraph")))

/-- 3.3.9 simplified reading: a non-`rdf:type`, non-`sd:defaultGraph` triple from a derivable
`sd:Dataset` does not point to a derivable `sd:Graph`. -/
def defaultGraphLinked (cl g : Graph) : Bool :=
  g.all (fun t =>
    !(t.p != rdfType && t.p != .sd "defaultGraph" && typedIn cl t.s (.sd "Dataset")
        && typedIn cl t.o (.sd "Graph")))

/-- All usage conditions of Section 3 together ("make use of the vocabulary ... in accordance
with the usage specified in section 3"): the IRI-object sentences of 3.2.1 and 3.2.18, the MUST
sentences of 3.2.17, 3.3.8 and 3.3.9.  The two `owl:InverseFunctionalProperty` typings are not
conditions on descriptions (they license `owl:sameAs`, see `ifpSameAs`); the first version of this
module wrongly included a syntactic inverse-functionality test here (corrected after review
NSPP-32). -/
def usageOK (voc g : Graph) : Bool :=
  let cl := closureWith voc g
  endpointObjectsAreIris g && nameObjectsAreIris g &&
  namedGraphsHaveName g && datasetsHaveDefaultGraph voc g &&
  namedGraphsLinked cl g && defaultGraphLinked cl g

/-- `owl:sameAs`. -/
def owlSameAs : Iri := .owl "sameAs"

/-- 3.2.1, 3.2.12, meaning of `type: owl:InverseFunctionalProperty`, as the OWL 2 RL rule
`prp-ifp` (OWL 2 Profiles, Table 5): from `T(?p, rdf:type, owl:InverseFunctionalProperty)`,
`T(?x1, ?p, ?y)`, `T(?x2, ?p, ?y)` infer `T(?x1, owl:sameAs, ?x2)`.  The inverse-functional
properties are read from the vocabulary `voc`; the result is every such `owl:sameAs` triple
(including the reflexive ones the rule also yields).  Further OWL equality reasoning
(`eq-rep-*`) is delegated to OWL 2. -/
def ifpSameAs (voc g : Graph) : Graph :=
  let ifps := (voc.filter (fun t => t.p == rdfType && t.o == .iri (.owl "InverseFunctionalProperty"))).map (·.s)
  g.flatMap (fun t1 => if ifps.contains (.iri t1.p) then
    (g.filter (fun t2 => t2.p == t1.p && t2.o == t1.o)).map (fun t2 => (⟨t1.s, owlSameAs, t2.s⟩ : Triple))
    else [])

/-- The non-reflexive `owl:sameAs` consequences of the inverse-functional typings. -/
def ifpIdentifications (voc g : Graph) : Graph :=
  (ifpSameAs voc g).filter (fun t => t.s != t.o)

/-! ### Completeness of the executable closure, relative to a fixpoint check -/

/-- The rule set is closed on `c`: every rule conclusion from two members of `c` is in `c`.
Only first premises with a schema predicate matter (`ruleOut_nonschema`). -/
def closedUnder (c : Graph) : Bool :=
  c.all (fun t1 => !isSchemaP t1.p || c.all (fun t2 => (ruleOut t1 t2).all (fun t => c.contains t)))

/-- No rule fires on a first premise whose predicate is not a schema predicate. -/
theorem ruleOut_nonschema {t1 t2 : Triple} (h : isSchemaP t1.p = false) : ruleOut t1 t2 = [] := by
  unfold isSchemaP at h
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  unfold ruleOut
  cases t1.o <;> simp [h1, h2, h3, h4]

/-- Completeness: if `c` contains `g0` and is closed under the rules, every triple derivable from
`g0` is in `c`.  Together with `closure_sound`, a closure that passes the decidable fixpoint
check is exactly the set of derivable triples. -/
theorem derives_in_closed {g0 c : Graph} (hsub : g0.all (fun t => c.contains t) = true)
    (hc : closedUnder c = true) : ∀ t, Derives g0 t → t ∈ c := by
  intro t hd
  induction hd with
  | base h =>
      have := List.all_eq_true.mp hsub _ h
      exact List.contains_iff_mem.mp this
  | @rule t1 t2 t _ _ hr ih1 ih2 =>
      cases hs : isSchemaP t1.p with
      | false => rw [ruleOut_nonschema hs] at hr; cases hr
      | true =>
          have h1 := List.all_eq_true.mp hc _ ih1
          simp only [hs, Bool.not_true, Bool.false_or] at h1
          have h2 := List.all_eq_true.mp h1 _ ih2
          have h3 := List.all_eq_true.mp h2 _ hr
          exact List.contains_iff_mem.mp h3

/-- With a closed closure, `instOf` is exact: it decides `InstanceOf`. -/
theorem instOf_iff_of_closed {voc g : Graph}
    (hsub : (voc ++ g).all (fun t => (closureWith voc g).contains t) = true)
    (hc : closedUnder (closureWith voc g) = true) (x : Term) (c : Iri) :
    instOf voc g x c = true ↔ InstanceOf (voc ++ g) x c := by
  constructor
  · exact instOf_sound
  · intro h
    unfold instOf
    exact List.contains_iff_mem.mpr (derives_in_closed hsub hc _ h)

/-- 3.2.5 "this specification does not make any conformance requirements on the compatibility of
an advertised entailment profile with the advertised entailment regime": the vocabulary has no
formula relating the four entailment properties to each other (they share no domain and range
pair that couples them). -/
theorem no_regime_profile_coupling :
    (docTriples.filter (fun t => t.p == .rdfs "subPropertyOf" &&
        (t.o == .iri (.sd "defaultEntailmentRegime") || t.o == .iri (.sd "entailmentRegime") ||
         t.o == .iri (.sd "defaultSupportedEntailmentProfile") ||
         t.o == .iri (.sd "supportedEntailmentProfile")))).isEmpty = true := by
  decide

/-- Validation of the rule set on the vocabulary itself: `sd:Language` instances are
`sd:Feature` instances, and by 3.2.2 the range of `sd:feature` makes anything related by a
sub-property of `sd:feature` a Feature (here via `sd:extensionFunction`, range `sd:Function`). -/
theorem language_is_feature :
    InstanceOf (fileTriples ++ [tr (.sd "SPARQL11Query") rdfType (.sd "Language")])
      (.iri (.sd "SPARQL11Query")) (.sd "Feature") := by
  have hsub : tr (.sd "Language") (.rdfs "subClassOf") (.sd "Feature") ∈
      (fileTriples ++ [tr (.sd "SPARQL11Query") rdfType (.sd "Language")]) := by decide
  have hty : tr (.sd "SPARQL11Query") rdfType (.sd "Language") ∈
      (fileTriples ++ [tr (.sd "SPARQL11Query") rdfType (.sd "Language")]) := by decide
  exact Derives.rule (Derives.base hsub) (Derives.base hty) (by decide)


end Owl2Verify.SemWeb.Full.SparqlServiceDescription
