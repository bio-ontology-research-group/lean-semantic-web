import Owl2Verify.SemWeb.Full.SchemaOrg.Instance

/-!
  Owl2Verify.SemWeb.Full.SchemaOrg.Examples
  The worked examples and stated cases of the data model page, as data graphs checked against
  the vocabulary fragment.  The JSON-LD of the page's example is turned into triples by hand
  (JSON-LD to RDF is another specification); everything else is the page's own case.
  Expected results come from the page text (quoted at each check).
-/

namespace Owl2Verify.SemWeb.Full.SchemaOrg
namespace Ex

/-- Abbreviations. -/
abbrev T := Node.t
def str (s : String) : Obj Node := .lit ⟨s, none⟩
def ty (n : Node) (c : Term) : Triple Node := ⟨n, T .rdf_type, .res (T c)⟩
def tr (n : Node) (p : Term) (o : Obj Node) : Triple Node := ⟨n, T p, o⟩

def strictNoColl := cfgWith false false
def strict := cfgWith true false
def lenient := cfgWith true true

/-! ## Multiple Values and Collections: the Recipe example

  "In JSON-LD, you can use the @list keyword to explicitly define an ordered list of values:
  { "@context": "https://schema.org", "@type": "Recipe", "name": "Simple Cake",
    "recipeInstructions": { "@list": [ "Mix ingredients", "Bake for 30 minutes",
    "Let it cool" ] } }" -/

def steps : List (Obj Node) := [str "Mix ingredients", str "Bake for 30 minutes", str "Let it cool"]

/-- The RDF list built from the `@list` (cells are blank nodes 0, 1, 2). -/
def stepList : Node × Graph Node := Graph.encodeList VN .b 0 steps

def recipe : Graph Node :=
  [ty (.e 1) .Recipe, tr (.e 1) .name (str "Simple Cake"),
   tr (.e 1) .recipeInstructions (.res stepList.1)] ++ stepList.2

/-- "RDF Lists (rdf:List): An ordered list of elements, represented using rdf:first and
    rdf:rest": the list decodes to the three steps, in order. -/
theorem recipe_list_decodes :
    Graph.collectionElems VN recipe (.b 0) = some steps := by decide +kernel

/-- "the declared range of the property applies to the individual elements within the
    collection": recipeInstructions ranges over CreativeWork, ItemList, Text, and each element is
    Text, so a collection-aware checker finds nothing. -/
theorem recipe_ok_with_collections : check strict frag recipe = [] := by decide +kernel

/-- "Schema.org does not require all parsers to support RDF containers/collections": a parser
    without collection support sees the list node itself as the value, which is of none of the
    expected types; the finding is a warning, never an error. -/
theorem recipe_without_collections :
    check strictNoColl frag recipe = [.unexpectedRange (.e 1) (T .recipeInstructions) (.res (.b 0))] := by
  decide +kernel

/-! ## Containers: "if a property's range includes HowToStep, and the property value is an RDF List
  of steps, each element in that list is expected to conform to HowToStep" (here with an rdf:Seq). -/

def howto (second : Term) : Graph Node :=
  [ty (.e 1) .Recipe, tr (.e 1) .step (.res (.b 10)), ty (.b 10) .rdf_Seq,
   ⟨.b 10, .cm 1, .res (.e 2)⟩, ⟨.b 10, .cm 2, .res (.e 3)⟩,
   ty (.e 2) .HowToStep, ty (.e 3) second]

theorem howto_steps_ok : check strict frag (howto .HowToStep) = [] := by decide +kernel

/-- A Person among the steps is not of an expected type: the strict checker flags the
    container value; the lenient checker accepts it, because the element is an IRI and "URL
    [can] be used with all properties". -/
theorem howto_person :
    check strict frag (howto .Person) = [.unexpectedRange (.e 1) (T .step) (.res (.b 10))] ∧
    check lenient frag (howto .Person) = [] := by decide +kernel

/-- With a blank node as the wrong-typed step, the strict checker flags the container value. -/
def howtoBlank : Graph Node :=
  [ty (.e 1) .Recipe, tr (.e 1) .step (.res (.b 10)), ty (.b 10) .rdf_Bag,
   ⟨.b 10, .cm 1, .res (.b 11)⟩, ty (.b 11) .Person]

theorem howto_blank_person :
    check strict frag howtoBlank = [.unexpectedRange (.e 1) (T .step) (.res (.b 10))] := by
  decide +kernel

/-! ## Conformance -/

/-- "where we expect a property value of type Person, Place, Organization or some other
    subClassOf Thing, we will get a text string ... search engines will often accept this
    markup". -/
def bookTextAuthor : Graph Node := [ty (.e 5) .Book, tr (.e 5) .author (str "Jane Doe")]

theorem text_for_person :
    check strict frag bookTextAuthor = [.unexpectedRange (.e 5) (T .author) (str "Jane Doe")] ∧
    check lenient frag bookTextAuthor = [] := by decide +kernel

/-- "some types such as Role and URL can be used with all properties": a URL text value. -/
def ratingUrl : Graph Node :=
  [ty (.e 5) .AggregateRating, tr (.e 5) .ratingCount (str "https://example.org/count")]

theorem url_everywhere :
    check strict frag ratingUrl = [.unexpectedRange (.e 5) (T .ratingCount) (str "https://example.org/count")] ∧
    check lenient frag ratingUrl = [] := by decide +kernel

/-- Role (term page): "a 'member' role linking some SportsTeam to a player ... Such properties
    can be attached to a Role entity, which is then associated with the main entities using
    ordinary properties like 'member'". -/
def teamRole : Graph Node :=
  [ty (.e 6) .Organization, tr (.e 6) .member (.res (.b 20)), ty (.b 20) .OrganizationRole,
   tr (.b 20) .member (.res (.e 7)), ty (.e 7) .Person, tr (.b 20) .roleName (str "captain")]

theorem role_everywhere :
    check strict frag teamRole =
      [.unexpectedRange (.e 6) (T .member) (.res (.b 20)), .unexpectedDomain (.b 20) (T .member)] ∧
    check lenient frag teamRole = [] := by decide +kernel

/-- A non-numeric rating count is not rescued by any relaxation (Integer is not a Thing). -/
def ratingWords : Graph Node :=
  [ty (.e 5) .AggregateRating, tr (.e 5) .ratingCount (str "twenty-four")]

theorem integer_not_relaxed :
    check lenient frag ratingWords = [.unexpectedRange (.e 5) (T .ratingCount) (str "twenty-four")] := by
  decide +kernel

/-- Notes for toolmakers: "something might simultaneously be both a Book and a Product and be
    usefully described with properties from both types." -/
def bookProduct : Graph Node :=
  [ty (.e 8) .Book, ty (.e 8) .Product, tr (.e 8) .isbn (str "9780000000002"),
   tr (.e 8) .sku (str "X1"), tr (.e 8) .name (str "A book")]

theorem book_and_product : check strict frag bookProduct = [] := by decide +kernel

/-- "It is useful but not required for the relevant types to be included in such a
    description": an untyped description gets a domain warning only, and no error. -/
def untyped : Graph Node := [tr (.e 9) .sku (str "X1")]

theorem untyped_warning :
    check strict frag untyped = [.unexpectedDomain (.e 9) (T .sku)] ∧
    (referenceChecker strict frag).classify (.unexpectedDomain (.e 9) (T .sku)) = .warning := by
  decide +kernel

/-- "the schemas for Volcano suggest that since volcanoes are places, they may have fax
    numbers. Similarly, we list the unlikely (but not infeasible) possibility of a Country having
    'opening hours'." -/
def volcano : Graph Node :=
  [ty (.e 10) .Volcano, tr (.e 10) .faxNumber (str "+1 555 0100"),
   ty (.e 11) .Country, tr (.e 11) .openingHoursSpecification (.res (.b 30)),
   ty (.b 30) .OpeningHoursSpecification]

theorem volcano_fax_country_hours : check strict frag volcano = [] := by decide +kernel

/-- An enumeration member as a value: Offer availability InStock (InStock is a member of
    ItemAvailability, the range of availability). -/
def offer : Graph Node :=
  [ty (.e 12) .Offer, tr (.e 12) .availability (.res (T .InStock))]

theorem enumeration_member_value : check strict frag offer = [] := by decide +kernel

/-- `schema:Code` is superseded by SoftwareSourceCode: its use is reported (as a warning). -/
def oldCode : Graph Node := [ty (.e 13) .Code]

theorem superseded_reported : check strict frag oldCode = [.superseded (T .Code)] := by
  decide +kernel

/-- `additionalType` with a text IRI value types the node (sub-property of rdf:type). -/
def addType : Graph Node :=
  [tr (.e 14) .additionalType (str "https://schema.org/Product"), tr (.e 14) .sku (str "X2")]

theorem additionalType_types : check strict frag addType = [] := by decide +kernel

/-- Multiple values are an unordered set: reversing the triples gives the same findings. -/
theorem order_irrelevant_example :
    check strict frag teamRole.reverse = (check strict frag teamRole).reverse := by decide +kernel

/-! ## Background notes -/

/-- mainEntity: "mainEntity should be used for only the primary one" (a guideline: at most one
    value), while "about can refer to multiple entities/topics". -/
def mainEntityGuideline (g : Graph Node) (n : Node) : Bool := (g.values n (T .mainEntity)).length ≤ 1

def page : Graph Node :=
  [ty (.e 15) .WebPage, tr (.e 15) .mainEntity (.res (.e 16)), ty (.e 16) .Book,
   tr (.e 15) .about (.res (.e 16)), tr (.e 15) .about (.res (.e 17)), ty (.e 17) .Person]

theorem mainEntity_page :
    mainEntityGuideline page (.e 15) = true ∧ check strict frag page = [] := by decide +kernel

/-- identifier: "a PropertyValue pair ('name', 'identifier') pair can be used when a standard URI
    form of the identifier is unavailable ... a conventional short name for most identifier
    schemes (which should be used in lowercase form)".  Read as propertyID = scheme name,
    value = the identifier (see the observations). -/
def isLowerName (s : String) : Bool := s.toList.all fun c => !('A' ≤ c && c ≤ 'Z')

def doi : Graph Node :=
  [ty (.e 18) .Book, tr (.e 18) .identifier (.res (.b 40)), ty (.b 40) .PropertyValue,
   tr (.b 40) .propertyID (str "doi"), tr (.b 40) .value (str "10.1000/182")]

theorem identifier_propertyValue :
    check strict frag doi = [] ∧ isLowerName "doi" = true ∧ isLowerName "DOI" = false := by
  decide +kernel

/-! ## RDFS and OWL readings on the Volcano case -/

/-- Under the RDFS reading of `domainIncludes`, anything with a fax number is at once a
    ContactPoint, an Organization, a Person and a Place. -/
theorem rdfs_reading_fax {Δ : Type} (I : Interp Node Δ) (h : RdfsDomainSat frag I) {x y : Δ}
    (hp : I.pext (T .faxNumber) x y) :
    I.cext (T .Person) x ∧ I.cext (T .ContactPoint) x ∧ I.cext (T .Organization) x := by
  have h1 : (T .faxNumber, T .Person) ∈ frag.domainIncludes := by decide +kernel
  have h2 : (T .faxNumber, T .ContactPoint) ∈ frag.domainIncludes := by decide +kernel
  have h3 : (T .faxNumber, T .Organization) ∈ frag.domainIncludes := by decide +kernel
  exact ⟨h _ _ h1 x y hp, h _ _ h2 x y hp, h _ _ h3 x y hp⟩

/-- The Volcano graph, with the fax number as a node, satisfies the union (OWL file) reading of
    the domains but not the RDFS reading: the volcano is not a Person. -/
def volcanoNode : Graph Node :=
  [ty (.e 10) .Volcano, tr (.e 10) .faxNumber (.res (.e 19))]

theorem volcano_union_not_rdfs :
    UnionDomainSat frag (canonical strict frag volcanoNode) ∧
    ¬ RdfsDomainSat frag (canonical strict frag volcanoNode) := by
  constructor
  · apply (domainOk_iff_unionDomain strict frag volcanoNode).mp
    have : (volcanoNode.all fun t => domainOk strict frag volcanoNode t.s t.p) = true := by
      decide +kernel
    intro t ht _ _
    exact List.all_eq_true.mp this t ht
  · intro h
    have hm : (T .faxNumber, T .Person) ∈ frag.domainIncludes := by decide +kernel
    have hn : isInstance strict frag volcanoNode (.e 10) (T .Person) = false := by decide +kernel
    have := h _ _ hm (.e 10) (.e 19) (by simp [canonical, volcanoNode, tr])
    simp [canonical] at this
    rw [hn] at this
    exact Bool.false_ne_true this

end Ex
end Owl2Verify.SemWeb.Full.SchemaOrg
