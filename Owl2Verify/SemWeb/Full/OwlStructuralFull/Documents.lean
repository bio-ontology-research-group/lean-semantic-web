import Owl2Verify.SemWeb.Full.OwlStructuralFull.Parser

/-!
# OWL 2 Structural Specification: ontology documents, versioning, redirection, canonical
parsing of functional-style documents, the axiom closure, the media type

Part 10 of `Owl2Verify.SemWeb.Full.OwlStructuralFull` (completion pass, December 2026):

* §3.1 / §3.3 ontology series, the current version, publishing a new version;
* §3.2 redirection ("The result of accessing the ontology document via DI MUST be the same as if
  the ontology were accessed via I") and the accessibility conditions relative to an IRI;
* §3.6 canonical parsing instantiated with the functional-style syntax of §3.7 (the parser of
  `Parser.lean`); only retrieval stays a parameter;
* §3.4 / §5.6.2 the axiom closure with a check that anonymous individuals of different
  ontologies are standardised apart;
* §12 the media type registration.
-/

namespace Owl2Verify.SemWeb.Full.OwlStructuralFull

/-! ## §3.1, §3.3 Ontology series and versions -/

/-- §3.1 "The ontology IRI and the version IRI together identify a particular version from an
ontology series — the set of all the versions of a particular ontology identified using a common
ontology IRI. In each ontology series, exactly one ontology version is regarded as the current
one." -/
structure OntologySeries where
  seriesIRI : IRI
  versions : List Ontology
  current : Ontology

/-- Well-formed series: the current version is one of the versions; every version has the
series IRI as ontology IRI; §3.3 "each version in the series is assigned a different version
IRI". -/
def OntologySeries.wellFormed (s : OntologySeries) : Bool :=
  s.versions.contains s.current &&
  s.versions.all (fun O => O.ontologyIRI == some s.seriesIRI) &&
  (s.versions.map (·.versionIRI)).eraseDups.length == s.versions.length

/-- §3.3 "The ontology document of the ontology representing the current version of the series
SHOULD be accessible via the ontology IRI and, if present, via its version IRI as well; the
ontology documents of the previous versions SHOULD be accessible solely via their respective
version IRIs." `store I` is the ontology obtained by accessing `I`. ("Solely": the ontology IRI
gives the current version, so no previous version is accessible via it.) -/
def SeriesAccessible (store : Store) (s : OntologySeries) : Prop :=
  store s.seriesIRI = some s.current ∧
  ∀ O ∈ s.versions, ∀ vi ∈ O.versionIRI.toList, store vi = some O

instance (store : Store) (s : OntologySeries) : Decidable (SeriesAccessible store s) := by
  unfold SeriesAccessible; exact inferInstance

/-- §3.3 "When a new version O in the ontology series is created, the ontology document of O
SHOULD replace the one accessible via the ontology IRI (and it SHOULD also be accessible via its
version IRI)." -/
def publishNewVersion (store : Store) (s : OntologySeries) (O : Ontology) :
    Store × OntologySeries :=
  (fun i => if i = s.seriesIRI then some O else if O.versionIRI = some i then some O else store i,
   { s with versions := s.versions ++ [O], current := O })

/-- Publishing preserves the accessibility conventions, provided the new version IRI is fresh and
no previous version uses the ontology IRI as its version IRI (Observation 19 of the coverage
file: §3.1 allows a version IRI equal to the ontology IRI, which breaks this). -/
theorem publish_preserves (store : Store) (s : OntologySeries) (O : Ontology)
    (h : SeriesAccessible store s)
    (hold : ∀ O' ∈ s.versions, ∀ vi ∈ O'.versionIRI.toList,
      vi ≠ s.seriesIRI ∧ O.versionIRI ≠ some vi) :
    SeriesAccessible (publishNewVersion store s O).1 (publishNewVersion store s O).2 := by
  obtain ⟨_, h2⟩ := h
  refine ⟨by simp [publishNewVersion], ?_⟩
  intro O' hO' vi hvi
  simp only [publishNewVersion, List.mem_append, List.mem_singleton] at hO' ⊢
  rcases hO' with hO' | rfl
  · obtain ⟨hne1, hne2⟩ := hold O' hO' vi hvi
    simp [hne1, hne2, h2 O' hO' vi hvi]
  · have hv : O'.versionIRI = some vi := by simpa using hvi
    by_cases hs : vi = s.seriesIRI <;> simp [hs, hv]

/-! ## §3.2 Accessibility and redirection -/

/-- §3.2 "If O does not contain an ontology IRI ... the ontology document of O MAY be accessible
via any IRI. If O contains an ontology IRI OI but no version IRI, then the ontology document of
O SHOULD be accessible via the IRI OI. If O contains an ontology IRI OI and a version IRI VI,
then the ontology document of O SHOULD be accessible via the IRI VI; furthermore, if O is the
current version ..., also ... via the IRI OI." As a condition on an ontology obtained by
accessing `I`: `I` is one of the IRIs the rules allow. -/
def accessibleViaOK (O : Ontology) (I : IRI) (isCurrent : Bool) : Bool :=
  match shouldBeAccessibleVia O isCurrent with
  | none => true
  | some l => l.contains I

/-- §3.2 redirection: "when a tool is used to access an ontology document at IRI I, the tool MAY
redirect I to a different IRI DI and access the ontology document via DI instead". `web I` is
the result of accessing `I` itself, `cache DI` the result of accessing the redirected IRI. -/
def accessVia (web cache : Store) (redirect : IRI → Option IRI) (I : IRI) : Option Ontology :=
  match redirect I with
  | some DI => cache DI
  | none => web I

/-- §3.2 "The result of accessing the ontology document via DI MUST be the same as if the
ontology were accessed via I." -/
def RedirectionOK (web cache : Store) (redirect : IRI → Option IRI) : Prop :=
  ∀ I DI, redirect I = some DI → cache DI = web I

theorem accessVia_eq {web cache : Store} {redirect : IRI → Option IRI}
    (h : RedirectionOK web cache redirect) (I : IRI) : accessVia web cache redirect I = web I := by
  unfold accessVia
  split
  · rename_i DI hr; exact h I DI hr
  · rfl

/-- §3.2 example: the document that should be accessible via <http://www.example.com/my> is
stored at <file:///usr/local/ontologies/example.owl>. "if the ontology contains only the
ontology IRI, then the ontology IRI should be equal to <http://www.example.com/my>, and if the
ontology contains both the ontology IRI and the version IRI, then one of them should be equal to
<http://www.example.com/my>." -/
example :
    let my : IRI := ⟨"http://www.example.com/my"⟩
    let O1 : Ontology := ⟨some my, none, [], [], []⟩
    let O2 : Ontology := ⟨some my, some ⟨"http://www.example.com/my/2.0"⟩, [], [], []⟩
    let O3 : Ontology := ⟨some ⟨"http://www.example.com/other"⟩, none, [], [], []⟩
    let file : IRI := ⟨"file:///usr/local/ontologies/example.owl"⟩
    let web : Store := fun i => if i = my then some O1 else none
    let cache : Store := fun i => if i = file then some O1 else none
    let redirect : IRI → Option IRI := fun i => if i = my then some file else none
    accessVia web cache redirect my = some O1 ∧
    accessibleViaOK O1 my true = true ∧ accessibleViaOK O2 my true = true ∧
    accessibleViaOK O2 my false = false ∧ accessibleViaOK O3 my true = false := by decide +kernel

/-! ## §3.3 example -/

/-- §3.3: "The ontology document containing the current version of an ontology series might be
accessible via the IRI <http://www.example.com/my>, as well as via the version-specific IRI
<http://www.example.com/my/2.0>. When a new version is created, the ontology document of the
previous version should remain accessible via <http://www.example.com/my/2.0>; the ontology
document of the new version, called, say, <http://www.example.com/my/3.0>, should be made
accessible via both <http://www.example.com/my> and <http://www.example.com/my/3.0>." -/
theorem versioning_example :
    let my : IRI := ⟨"http://www.example.com/my"⟩
    let v2 : Ontology := ⟨some my, some ⟨"http://www.example.com/my/2.0"⟩, [], [], []⟩
    let v3 : Ontology := ⟨some my, some ⟨"http://www.example.com/my/3.0"⟩, [], [],
      [.Declaration [] ⟨.Class, ⟨"http://www.example.com/my#New"⟩⟩]⟩
    let store : Store := fun i =>
      if i = my then some v2 else if i = ⟨"http://www.example.com/my/2.0"⟩ then some v2 else none
    let s : OntologySeries := ⟨my, [v2], v2⟩
    let r := publishNewVersion store s v3
    s.wellFormed = true ∧ SeriesAccessible store s ∧ r.2.wellFormed = true ∧
    SeriesAccessible r.1 r.2 ∧ r.1 ⟨"http://www.example.com/my/2.0"⟩ = some v2 ∧
    r.1 my = some v3 ∧ r.1 ⟨"http://www.example.com/my/3.0"⟩ = some v3 := by decide +kernel

/-- §3.1 "The version IRI MAY be, but need not be, equal to the ontology IRI." If a previous
version used the ontology IRI as its version IRI, publishing a new version cannot keep it
accessible via its version IRI (Observation 19). The §3.3 accessibility conventions are SHOULDs,
which `SeriesAccessible` states as hard requirements; §3.3 also says "each version in the series
is assigned a different version IRI", so the sensible reading is that a version may use the
ontology IRI as its version IRI only while it is current. -/
theorem versioning_conflict :
    let my : IRI := ⟨"http://www.example.com/my"⟩
    let v1 : Ontology := ⟨some my, some my, [], [], []⟩
    let v2 : Ontology := ⟨some my, some ⟨"http://www.example.com/my/2.0"⟩, [], [], []⟩
    let store : Store := fun i => if i = my then some v1 else none
    let s : OntologySeries := ⟨my, [v1], v1⟩
    let r := publishNewVersion store s v2
    SeriesAccessible store s ∧ ¬ SeriesAccessible r.1 r.2 := by decide +kernel

/-! ## §3.6 Canonical parsing of functional-style ontology documents -/

/-- §3.6 with the functional-style syntax of §3.7 as "the relevant syntax": a document is its
text; CP 2.2 `Decl(D)` = the declaration axioms of the parsed ontology, `Imp(D)` = its
`directlyImportsDocuments`; CP 3.3 "populate" = the parse result (the functional-style syntax
names the entity type at every position, so the declarations are not needed to disambiguate).
Retrieval (CP 2.1) is the only parameter. -/
def fssSyntax (retrieve : IRI → Option String) : ParsingSyntax String where
  retrieve := retrieve
  decl := fun d => match parseOntologyDocumentStd d with
    | some doc => declaredEntities doc.ontology.axioms
    | none => []
  imp := fun d => match parseOntologyDocumentStd d with
    | some doc => doc.ontology.directlyImportsDocuments
    | none => []
  populate := fun d _ => (parseOntologyDocumentStd d).map (·.ontology)

/-- Two documents that import each other (§3.6 "imports are allowed to be cyclic"); the class
`http://a/C` is declared in the second and used in the first. -/
def cpDoc1 : String :=
  "Ontology(<http://a/o1> Import(<http://a/o2>) SubClassOf(<http://a/C> <http://a/D>))"
/-- See `cpDoc1`. -/
def cpDoc2 : String :=
  "Ontology(<http://a/o2> Import(<http://a/o1>) Declaration(Class(<http://a/C>)) " ++
  "Declaration(Class(<http://a/D>)))"
/-- Retrieval for the example. -/
def cpRetrieve (i : IRI) : Option String :=
  if i = ⟨"http://a/o1"⟩ then some cpDoc1 else if i = ⟨"http://a/o2"⟩ then some cpDoc2 else none

/-- The empty datatype map (only `rdfs:Literal` built in), for the canonical-parsing example. -/
def dmEmpty : DatatypeMapParam := ⟨[], fun _ _ => true, fun _ _ _ => true⟩

/-- §3.6 canonical parsing of the two documents: CP 2 visits both (the cycle stops), CP 3
parses both; the declaration of `http://a/C` in the imported document is collected. -/
theorem canonicalParse_cyclic_example :
    ((canonicalParse (fssSyntax cpRetrieve) dmEmpty true 10 ⟨"http://a/o1"⟩).map
      (·.map (·.1))) = some [⟨"http://a/o1"⟩, ⟨"http://a/o2"⟩] := by decide +kernel

/-! ## §3.4, §5.6.2 Standardising anonymous individuals apart, checked -/

/-- The axioms of each ontology of the import closure after renaming (the parts of
`standardizeApart`). -/
def renamedParts : Nat → List Ontology → List (List Axiom)
  | _, [] => []
  | 0, O :: rest => O.axioms :: renamedParts 1 rest
  | k + 1, O :: rest =>
      O.axioms.map (Axiom.mapAnon (freshNodeID (k + 1))) :: renamedParts (k + 2) rest

theorem standardizeApart_eq : ∀ k cl, standardizeApart k cl = (renamedParts k cl).flatten
  | _, [] => rfl
  | 0, O :: rest => by
    simp only [standardizeApart, renamedParts, List.flatten_cons, standardizeApart_eq 1 rest]
  | k + 1, O :: rest => by
    simp only [standardizeApart, renamedParts, List.flatten_cons, standardizeApart_eq (k + 2) rest]

/-- Pairwise disjointness of a list of lists. -/
def pairwiseDisjointB : List (List String) → Bool
  | [] => true
  | a :: rest => rest.all (fun b => a.all (fun x => !b.contains x)) && pairwiseDisjointB rest

theorem pairwiseDisjointB_spec : ∀ L : List (List String), pairwiseDisjointB L = true →
    L.Pairwise (fun a b => ∀ x ∈ a, x ∉ b)
  | [], _ => List.Pairwise.nil
  | a :: rest, h => by
    simp only [pairwiseDisjointB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine List.Pairwise.cons ?_ (pairwiseDisjointB_spec rest h.2)
    intro b hb x hx hxb
    have := h.1 b hb x hx
    rw [List.contains_iff_mem.mpr hxb] at this
    cases this

/-- §5.6.2 "the anonymous individuals from different ontologies in the import closure of O are
treated as being different": the node IDs of the renamed parts are pairwise disjoint. -/
def standardizedApartOK (cl : List Ontology) : Bool :=
  pairwiseDisjointB ((renamedParts 0 cl).map (·.flatMap Axiom.anons))

/-- The axiom closure, returned only when the renaming really standardised the anonymous
individuals apart. -/
def axiomClosureChecked (store : Store) (fuel : Nat) (O : Ontology) : Option (List Axiom) :=
  if standardizedApartOK (importClosure store fuel O) then some (axiomClosure store fuel O)
  else none

theorem axiomClosureChecked_spec {store : Store} {fuel : Nat} {O : Ontology} {Ax : List Axiom}
    (h : axiomClosureChecked store fuel O = some Ax) :
    Ax = (renamedParts 0 (importClosure store fuel O)).flatten ∧
    ((renamedParts 0 (importClosure store fuel O)).map (·.flatMap Axiom.anons)).Pairwise
      (fun a b => ∀ x ∈ a, x ∉ b) := by
  unfold axiomClosureChecked at h
  split at h
  · rename_i hok
    cases h
    exact ⟨standardizeApart_eq 0 _, pairwiseDisjointB_spec _ hok⟩
  · cases h

/-- A renamed node ID contains `#`, which no SPARQL `BLANK_NODE_LABEL` contains: renamed IDs
never clash with node IDs written in a document. -/
theorem matchBLANK_NODE_LABEL_hash (s : List Char) (h : '#' ∈ s) :
    matchBLANK_NODE_LABEL s = false := by
  unfold matchBLANK_NODE_LABEL
  split
  · rename_i rest
    have hr : '#' ∈ rest := by
      simp only [List.mem_cons] at h
      rcases h with h | h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h
    match rest, hr with
    | c :: cs, hr =>
      simp only [matchPN_LOCAL, Bool.and_eq_false_iff]
      rcases List.mem_cons.mp hr with rfl | hcs
      · exact Or.inl (by decide)
      · right
        unfold matchPNTail
        split
        · rename_i hl; simp [List.getLast?_eq_none_iff.mp hl] at hcs
        · simp only [Bool.and_eq_false_iff]
          left
          cases hall : cs.all (fun c => isPN_CHARS c || c == '.')
          · rfl
          · exact absurd (List.all_eq_true.mp hall '#' hcs) (by decide)
  · rfl

/-! ## §12 Internet media type, file extension, Macintosh file type -/

/-- §12 the registration template, as data. -/
structure MediaTypeRegistration where
  typeName : String
  subtypeName : String
  requiredParameters : List String
  optionalParameters : List (String × String)
  magicNumbers : List String
  fileExtensions : List String
  macFileTypes : List String
  baseIRIConstructs : Bool
  intendedUsage : String
  deriving Repr

/-- §12 "The Internet Media Type / MIME Type for the OWL functional-style Syntax is
text/owl-functional. It is recommended that OWL functional-style Syntax files have the extension
.ofn (all lowercase) on all platforms ... file type of TEXT"; "Required parameters None";
"Optional parameters charset ... the value of charset should be UTF-8"; "Magic number(s) ...
"Prefix" or "Ontology" (case dependent) near the beginning of the document"; "Base IRI There
are no constructs in the OWL functional-style Syntax to change the Base IRI"; "Intended usage
COMMON". -/
def owlFunctionalMediaType : MediaTypeRegistration where
  typeName := "text"
  subtypeName := "owl-functional"
  requiredParameters := []
  optionalParameters := [("charset", "UTF-8")]
  magicNumbers := ["Prefix", "Ontology"]
  fileExtensions := [".ofn"]
  macFileTypes := ["TEXT"]
  baseIRIConstructs := false
  intendedUsage := "COMMON"

/-- "There are no constructs in the OWL functional-style Syntax to change the Base IRI": `Base`
is not a keyword of the grammar. -/
example : keywords.contains "Base" = false := by decide

end Owl2Verify.SemWeb.Full.OwlStructuralFull
