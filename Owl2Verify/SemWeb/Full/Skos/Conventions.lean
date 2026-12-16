import Owl2Verify.SemWeb.Full.Skos.ExamplesA

/-!
  Owl2Verify.SemWeb.Full.Skos.Conventions
  The usage conventions of the SKOS Reference that have a checkable form.  They are not part of
  the data model ("there are no integrity conditions enforcing this convention", 4.6.3; "an
  application may reject such data but is not required to", 5.6.2), so they do not affect
  consistency; each is a Boolean check on an RDF graph as asserted (apply it to a closure to
  check entailed triples as well).  The convention of Section 8.1 that skos:broader and
  skos:narrower assert only "direct (i.e., immediate)" links is a check with the notion of
  "direct" (the intended hierarchy, which the text leaves to the application) as an argument;
  likewise the well-formedness of a language tag (Section 5.1, [BCP47]) is an argument.
-/

set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.Skos

/-- `x` is asserted to be in scheme `s`. -/
def inSchemeIn (g : Graph) (x s : Term) : Bool :=
  g.any fun w => decide (w.p = K .inScheme ∧ w.s = x ∧ w.o = s)

/-- `x` and `y` are asserted to be in a common scheme. -/
def shareScheme (g : Graph) (x y : Term) : Bool :=
  g.any fun w => decide (w.p = K .inScheme ∧ w.s = x) && inSchemeIn g y w.o

/-- Section 4.6.3: "The property skos:hasTopConcept is, by convention, used to link a concept
    scheme to the SKOS concept(s) which are topmost in the hierarchical relations for that
    scheme."  Read as: no top concept of a scheme has a skos:broader concept in that scheme. -/
def convTopConcept (g : Graph) : Bool :=
  g.all fun t => !(decide (t.p = K .hasTopConcept)) ||
    g.all fun u => !(decide (u.p = K .broader ∧ u.s = t.o)) || !(inSchemeIn g u.o t.s)

/-- Section 5.6.2: "By convention, RDF plain literals are always used in the object position of
    a triple, where the predicate is one of skos:prefLabel, skos:altLabel or skos:hiddenLabel."
    (also 6.5.4). -/
def convLabelsPlain (g : Graph) : Bool :=
  g.all fun t => !(decide (t.p ∈ [K .prefLabel, K .altLabel, K .hiddenLabel])) || t.o.isPlain

/-- Section 6.5.1: "By convention, the property skos:notation is only used with a typed literal
    in the object position of the triple" (also 6.5.4). -/
def convNotationTyped (g : Graph) : Bool :=
  g.all fun t => !(decide (t.p = K .notation)) || t.o.isTyped

/-- Section 6.5.3: "By convention, no two concepts in the same concept scheme are given the same
    notation." -/
def convUniqueNotation (g : Graph) : Bool :=
  g.all fun t => !(decide (t.p = K .notation)) ||
    g.all fun u => !(decide (u.p = K .notation ∧ u.o = t.o ∧ u.s ≠ t.s)) ||
      !(shareScheme g t.s u.s)

/-- Section 8.1: "By convention, the properties skos:broaderTransitive and
    skos:narrowerTransitive are not used to make assertions." -/
def convNoTransitiveAssertions (g : Graph) : Bool :=
  g.all fun t => !(decide (t.p ∈ [K .broaderTransitive, K .narrowerTransitive]))

/-- Section 8.1: "By convention, skos:broader and skos:narrower are only used to assert a direct
    (i.e., immediate) hierarchical link between two SKOS concepts."  "Direct" refers to the
    intended hierarchy, not to the graph, so it is the argument `direct c d` ("d is an immediate
    broader concept of c"); every asserted broader link must be direct, and every narrower link
    the converse of a direct one. -/
def convDirectLinks (direct : Term → Term → Bool) (g : Graph) : Bool :=
  g.all fun t =>
    (!decide (t.p = K .broader) || direct t.s t.o) &&
    (!decide (t.p = K .narrower) || direct t.o t.s)

/-- Section 5.1: "The language tag ... conforming to the syntax defined by [BCP47]": every plain
    literal's tag is well formed, where well-formedness (the ABNF of RFC 5646) is the argument
    `wellFormed`. -/
def convLangTagsWellFormed (wellFormed : String → Bool) (g : Graph) : Bool :=
  g.all fun t => match t.o with
    | .plain _ (some l) => wellFormed l
    | _ => true

/-- Section 8.1: with the intended hierarchy "B is directly below A", asserting A broader of C
    when C is below B below A is not direct. -/
theorem direct_links_check :
    let direct : Term → Term → Bool := fun c d => c == eA && d == eB
    convDirectLinks direct [tr eA (.skos .broader) eB] = true ∧
    convDirectLinks direct [tr eA (.skos .broader) eAnotherConcept] = false ∧
    convDirectLinks direct [tr eB (.skos .narrower) eA] = true := by
  decide +kernel

/-- Section 5.1: a stand-in well-formedness test (non-empty alphanumeric subtags separated by
    hyphens) accepts `en-GB` and rejects the empty tag and `en_GB`. -/
theorem lang_tag_check :
    let wf : String → Bool := fun l => !l.isEmpty && l.toList.all (fun c => c.isAlphanum || c == '-')
    convLangTagsWellFormed wf [tr eA (.skos .prefLabel) (.plain "x" (some "en-GB"))] = true ∧
    convLangTagsWellFormed wf [tr eA (.skos .prefLabel) (.plain "x" (some "en_GB"))] = false ∧
    convLangTagsWellFormed wf [tr eA (.skos .prefLabel) (.plain "x" none)] = true := by
  decide +kernel

/-- Section 10.6.1: "By convention, the SKOS mapping properties are only used to link concepts
    in different concept schemes." -/
def convMappingAcrossSchemes (g : Graph) : Bool :=
  g.all fun t => !(decide (t.p ∈ [K .mappingRelation, K .closeMatch, K .exactMatch,
      K .broadMatch, K .narrowMatch, K .relatedMatch])) || !(shareScheme g t.s t.o)

/-! ## Checks -/

/-- Section 4.6.3: Example 8, "whilst not strictly adhering to the usage convention for
    skos:hasTopConcept, is nevertheless consistent with the SKOS data model". -/
theorem ex8_breaks_topConcept_convention : convTopConcept ex8 = false ∧ Consistent ex8 :=
  ⟨by decide +kernel, ex8_consistent⟩

/-- Section 1.3: in the first graph <B> is the top concept and has no broader concept. -/
theorem ex13a_follows_topConcept_convention : convTopConcept ex13a = true := by decide +kernel

/-- Example 21 (6.5.4): preferred label a plain literal, notation a typed literal, as the
    conventions require. -/
theorem ex21_follows_literal_conventions :
    convLabelsPlain ex21 = true ∧ convNotationTyped ex21 = true := by decide +kernel

/-- Example 20 (6.4) uses a typed literal for skos:notation. -/
theorem ex20_follows_notation_convention : convNotationTyped ex20 = true := by decide +kernel

/-- A typed literal as preferred label, and a plain literal as notation, break the
    conventions of 5.6.2 and 6.5.1. -/
theorem literal_conventions_broken :
    convLabelsPlain [tr eA (.skos .prefLabel) (.typed "K" eChemicalSymbolNotation)] = false ∧
    convNotationTyped [tr eA (.skos .notation) (lit "K")] = false := by decide +kernel

/-- Section 6.5.3: two concepts of <MyScheme> with the same notation break the convention;
    in different schemes they do not. -/
theorem unique_notation_convention :
    convUniqueNotation
      [tr eA (.skos .notation) (.typed "1" eMyNotationDatatype),
       tr eB (.skos .notation) (.typed "1" eMyNotationDatatype),
       tr eA (.skos .inScheme) eMyScheme, tr eB (.skos .inScheme) eMyScheme] = false ∧
    convUniqueNotation
      [tr eA (.skos .notation) (.typed "1" eMyNotationDatatype),
       tr eB (.skos .notation) (.typed "1" eMyNotationDatatype),
       tr eA (.skos .inScheme) eMyScheme, tr eB (.skos .inScheme) eAnotherScheme] = true := by
  decide +kernel

/-- Section 8.5 (Examples 27, 28) and 8.1: the inferred graph of Example 28 asserts skos:broaderTransitive, which data
    by convention do not do; Example 27, the asserted graph, follows the convention. -/
theorem transitive_assertion_convention :
    convNoTransitiveAssertions ex28 = false ∧ convNoTransitiveAssertions ex27 = true := by
  decide +kernel

/-- Section 10.6.1: an exact match between two concepts of the same scheme breaks the
    convention, while the graph stays consistent. -/
theorem mapping_convention :
    convMappingAcrossSchemes
      [tr eA (.skos .exactMatch) eB, tr eA (.skos .inScheme) eMyScheme,
       tr eB (.skos .inScheme) eMyScheme] = false ∧
    convMappingAcrossSchemes
      [tr eA (.skos .exactMatch) eB, tr eA (.skos .inScheme) eMyScheme,
       tr eB (.skos .inScheme) eAnotherScheme] = true ∧
    Consistent [tr eA (.skos .exactMatch) eB, tr eA (.skos .inScheme) eMyScheme,
       tr eB (.skos .inScheme) eMyScheme] :=
  ⟨by decide +kernel, by decide +kernel, consistent_of_closure [] 5 (by decide +kernel)⟩

end Owl2Verify.SemWeb.Full.Skos
