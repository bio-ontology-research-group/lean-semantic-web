import Owl2Verify.SemWeb.Full.OwlManchester.Reverse

/-!
# OWL 2 Manchester Syntax: the example documents used for validation

* `quickRefVerbatim`: §3 Quick Reference exactly as printed (with its `...` placeholders);
* `quickRef`: the same with the placeholders filled in (edits listed below);
* `primerExample`: the Manchester-syntax version of the complete sample ontology in the
  appendix of the OWL 2 Primer (Second Edition), which the Note cites as "An example ontology in
  the Manchester OWL syntax";
* `rowsDoc`: a document written for this translation that exercises the table rows of §4.2
  not covered by the Quick Reference.

Edits made to turn the Quick Reference into a document of the grammar (the Note says "Not all
of the ontology makes logical sense" and marks omitted material with `...`):
1. every `Annotations: ...` became `Annotations: rdfs:comment "..."`;
2. every list continuation `,...` / `, ...` and the chain continuation `o...` was removed;
3. in the `AnnotationProperty: creator` frame, `Range: integer` became `Range: xsd:integer`
   (`integer` is a keyword, and the `Range:` of an annotation property takes an `IRI`).
-/

namespace Owl2Verify.SemWeb.Full.OwlManchester

/-- §3 Quick Reference, verbatim. -/
def quickRefVerbatim : Text := omn! "Prefix: : <http://ex.com/owl/families#>
Prefix: g: <http://ex.com/owl2/families#>

Ontology: <http://example.com/owl/families> <http://example.com/owl/families-v1>
  Import: <http://ex.com/owl2/families.owl>
  Annotations: creator John,
               Annotations: rdfs:comment \"Creation Year\"
                 creationYear 2008,
               mainClass Person

  ObjectProperty: hasWife
    Annotations: ...
    Characteristics: Functional, InverseFunctional, Reflexive, Irreflexive, Asymmetric, Transitive
    Domain: Annotations: rdfs:comment \"General domain\",
                         creator John
              Person,
            Annotations: rdfs:comment \"More specific domain\"
              Man
    Range: Person, Woman
    SubPropertyOf: hasSpouse, loves
    EquivalentTo: isMarriedTo ,...
    DisjointWith: hates ,...
    InverseOf: hasSpouse, inverse hasSpouse
    SubPropertyChain: Annotations: ... hasChild o hasParent o...

  DataProperty: hasAge
    Annotations: ...
    Characteristics: Functional
    Domain: Person ,...
    Range: integer ,...
    SubPropertyOf: hasVerifiedAge ,...
    EquivalentTo: hasAgeInYears ,...
    DisjointWith: hasSSN ,...

  AnnotationProperty: creator
    Annotations: ...
    Domain: Person ,...
    Range: integer ,...
    SubPropertyOf: initialCreator ,...

  Datatype: NegInt
    Annotations: ...
    EquivalentTo: integer[< 0]

  Class: Person
    Annotations: ...
    SubClassOf: owl:Thing that hasFirstName exactly 1 and hasFirstName only string[minLength 1]  ,...
    SubClassOf: hasAge exactly 1 and hasAge only not NegInt,...
    SubClassOf: hasGender exactly 1 and hasGender only {female , male} ,...
    SubClassOf: hasSSN max 1, hasSSN min 1
    SubClassOf: not hates Self, ...
    EquivalentTo: g:People ,...
    DisjointWith: g:Rock , g:Mineral ,...
    DisjointUnionOf: Annotations: ... Child, Adult
    HasKey: Annotations: ... hasSSN

  Individual: John
    Annotations: ...
    Types: Person , hasFirstName value \"John\" or hasFirstName value \"Jack\"^^xsd:string
    Facts: hasWife Mary, not hasChild Susan, hasAge 33, hasChild _:child1
    SameAs: Jack ,...
    DifferentFrom: Susan ,...

  Individual: _:child1
    Annotations: ...
    Types: Person ,...
    Facts: hasChild Susan ,...

  DisjointClasses: Annotations: ... g:Rock, g:Scissor, g:Paper
  EquivalentProperties: Annotations: ... hates, loathes, despises
  DisjointProperties: Annotations: ... hates, loves, indifferent
  EquivalentProperties: Annotations: ... favoriteNumber, g:favouriteNumber, g:favouriteInteger
  DisjointProperties: Annotations: ... favoriteInteger, favouriteReal
  SameIndividual: Annotations: ... John, Jack, Joe, Jim
  DifferentIndividuals: Annotations: ... John, Susan, Mary, Jill
"

/-- §3 Quick Reference with the placeholders filled in (edits 1-3 of the module comment). -/
def quickRef : Text := omn! "Prefix: : <http://ex.com/owl/families#>
Prefix: g: <http://ex.com/owl2/families#>

Ontology: <http://example.com/owl/families> <http://example.com/owl/families-v1>
  Import: <http://ex.com/owl2/families.owl>
  Annotations: creator John,
               Annotations: rdfs:comment \"Creation Year\"
                 creationYear 2008,
               mainClass Person

  ObjectProperty: hasWife
    Annotations: rdfs:comment \"...\"
    Characteristics: Functional, InverseFunctional, Reflexive, Irreflexive, Asymmetric, Transitive
    Domain: Annotations: rdfs:comment \"General domain\",
                         creator John
              Person,
            Annotations: rdfs:comment \"More specific domain\"
              Man
    Range: Person, Woman
    SubPropertyOf: hasSpouse, loves
    EquivalentTo: isMarriedTo
    DisjointWith: hates
    InverseOf: hasSpouse, inverse hasSpouse
    SubPropertyChain: Annotations: rdfs:comment \"...\" hasChild o hasParent

  DataProperty: hasAge
    Annotations: rdfs:comment \"...\"
    Characteristics: Functional
    Domain: Person
    Range: integer
    SubPropertyOf: hasVerifiedAge
    EquivalentTo: hasAgeInYears
    DisjointWith: hasSSN

  AnnotationProperty: creator
    Annotations: rdfs:comment \"...\"
    Domain: Person
    Range: xsd:integer
    SubPropertyOf: initialCreator

  Datatype: NegInt
    Annotations: rdfs:comment \"...\"
    EquivalentTo: integer[< 0]

  Class: Person
    Annotations: rdfs:comment \"...\"
    SubClassOf: owl:Thing that hasFirstName exactly 1 and hasFirstName only string[minLength 1]
    SubClassOf: hasAge exactly 1 and hasAge only not NegInt
    SubClassOf: hasGender exactly 1 and hasGender only {female , male}
    SubClassOf: hasSSN max 1, hasSSN min 1
    SubClassOf: not hates Self
    EquivalentTo: g:People
    DisjointWith: g:Rock , g:Mineral
    DisjointUnionOf: Annotations: rdfs:comment \"...\" Child, Adult
    HasKey: Annotations: rdfs:comment \"...\" hasSSN

  Individual: John
    Annotations: rdfs:comment \"...\"
    Types: Person , hasFirstName value \"John\" or hasFirstName value \"Jack\"^^xsd:string
    Facts: hasWife Mary, not hasChild Susan, hasAge 33, hasChild _:child1
    SameAs: Jack
    DifferentFrom: Susan

  Individual: _:child1
    Annotations: rdfs:comment \"...\"
    Types: Person
    Facts: hasChild Susan

  DisjointClasses: Annotations: rdfs:comment \"...\" g:Rock, g:Scissor, g:Paper
  EquivalentProperties: Annotations: rdfs:comment \"...\" hates, loathes, despises
  DisjointProperties: Annotations: rdfs:comment \"...\" hates, loves, indifferent
  EquivalentProperties: Annotations: rdfs:comment \"...\" favoriteNumber, g:favouriteNumber, g:favouriteInteger
  DisjointProperties: Annotations: rdfs:comment \"...\" favoriteInteger, favouriteReal
  SameIndividual: Annotations: rdfs:comment \"...\" John, Jack, Joe, Jim
  DifferentIndividuals: Annotations: rdfs:comment \"...\" John, Susan, Mary, Jill
"

/-- An IRI in the Quick Reference's default namespace. -/
def fam (l : Text) : IRI := omn! "http://ex.com/owl/families#" ++ l
/-- An IRI in the Quick Reference's `g:` namespace. -/
def fam2 (l : Text) : IRI := omn! "http://ex.com/owl2/families#" ++ l

/-- The signature the Quick Reference needs from its import `<http://ex.com/owl2/families.owl>`
(the data properties used without a frame; everything else defaults to object properties). -/
def quickRefImports : Sig where
  dataProps := [fam (omn! "hasFirstName"), fam (omn! "hasSSN"), fam (omn! "hasVerifiedAge"),
    fam (omn! "hasAgeInYears"), fam (omn! "favoriteNumber"), fam (omn! "favoriteInteger"),
    fam (omn! "favouriteReal"), fam2 (omn! "favouriteNumber"), fam2 (omn! "favouriteInteger")]

/-- OWL 2 Primer (Second Edition), Appendix 13 "The Complete Sample Ontology", Manchester
Syntax, verbatim. -/
def primerExample : Text := omn! "Prefix: : <http://example.com/owl/families/>
Prefix: xsd: <http://www.w3.org/2001/XMLSchema#>
Prefix: owl: <http://www.w3.org/2002/07/owl#>
Prefix: otherOnt: <http://example.org/otherOntologies/families/>
Ontology: <http://example.com/owl/families>
Import: <http://example.org/otherOntologies/families.owl>

ObjectProperty: hasWife
  SubPropertyOf: hasSpouse
  Domain:        Man
  Range:         Woman
ObjectProperty: hasParent
  InverseOf: hasChild
ObjectProperty: hasSpouse
  Characteristics: Symmetric
ObjectProperty: hasChild
  Characteristics: Asymmetric
ObjectProperty: hasRelative
  Characteristics: Reflexive
ObjectProperty: parentOf
  Characteristics: Irreflexive
ObjectProperty: hasHusband
  Characteristics: Functional
  Characteristics: InverseFunctional
ObjectProperty: hasAncestor
  Characteristics: Transitive
ObjectProperty: hasGrandparent
  SubPropertyChain: hasParent o hasParent
ObjectProperty: hasUncle
  SubPropertyChain: hasFather o hasBrother
ObjectProperty: hasFather
  SubPropertyOf: hasParent
ObjectProperty: hasBrother
ObjectProperty: hasDaughter
ObjectProperty: hasSon
ObjectProperty: loves

DisjointProperties: hasParent, hasSpouse
DisjointProperties: hasSon,    hasDaughter
EquivalentProperties: hasChild, otherOnt:child
EquivalentProperties: hasAge,   otherOnt:age

DataProperty: hasAge
  Domain: Person
  Range:  xsd:nonNegativeInteger
  Characteristics: Functional
DataProperty: hasSSN

Datatype: personAge
  EquivalentTo: integer[<= 0 , >= 150]
Datatype: minorAge
  EquivalentTo: integer[<= 0 , >= 18]
Datatype: majorAge
   EquivalentTo: personAge and not minorAge
Datatype: toddlerAge
   EquivalentTo: { 1, 2 }
Datatype: minorAge

Class: Woman
  SubClassOf: Person
Class: Mother
  SubClassOf:   Woman
  EquivalentTo: Woman and Parent
Class: Person
  Annotations:  rdfs:comment \"Represents the set of all people.\"
  EquivalentTo: Human
  HasKey: hasSSN
Class: Parent
  EquivalentTo: hasChild some Person
  EquivalentTo: Mother or Father
Class: ChildlessPerson
  EquivalentTo: Person and not Parent
  SubClassOf:   Person and not (inverse hasParent some owl:Thing)
Class: Grandfather
  SubClassOf: Man and Parent
Class: HappyPerson
  EquivalentTo: hasChild only Happy and hasChild some Happy
Class: JohnsChildren
  EquivalentTo: hasParent value John
Class: NarcisticPerson
  EquivalentTo: loves Self
Class: Orphan
  EquivalentTo: inverse hasChild only Dead
Class: Teenager
 SubClassOf: hasAge some integer[<= 13 , >= 19]
Class: Man
  SubClassOf: Annotations: rdfs:comment \"States that every man is a person.\" Person
Class: MyBirthdayGuests
  EquivalentTo: { Bill, John, Mary }
Class: Father
  SubClassOf: Man and Parent
Class: X
  SubClassOf:   Parent and hasChild max 1 and hasChild only Female
  EquivalentTo: {Mary, Bill, Meg} and Female
Class: Adult
Class: Dead
Class: Father
Class: Female
Class: Happy
Class: Human
Class: SocialRole
Class: YoungChild

DisjointClasses: Mother, Father, YoungChild
DisjointClasses: Woman, Man
EquivalentClasses: Adult, otherOnt:Grownup

Individual: Mary
  Types: Person
  Types: Woman
Individual: Jack
  Types: Person and not Parent
Individual: John
  Types: Father
  Types: hasChild max 4 Parent
  Types: hasChild min 2 Parent
  Types: hasChild exactly 3 Parent
  Types: hasChild exactly 5
  Facts: hasAge \"51\"^^xsd:integer
  Facts: hasWife Mary
  DifferentFrom: Bill
Individual: Bill
  Facts: not hasWife     Mary
  Facts: not hasDaughter Susan
Individual: James
  SameAs: Jim
Individual: Jack
  Facts: not hasAge \"53\"^^xsd:integer
Individual: Father
 Types: SocialRole
Individual: Meg
Individual: Susan
Individual: Jim
Individual: otherOnt:JohnBrown
Individual: otherOnt:MaryBrown

SameIndividual: John, otherOnt:JohnBrown
SameIndividual: Mary, otherOnt:MaryBrown
"

/-- An IRI in the Primer's default namespace. -/
def pfam (l : Text) : IRI := omn! "http://example.com/owl/families/" ++ l

/-- A document exercising the table rows of §4.2 that the Quick Reference does not use. -/
def rowsDoc : Text := omn! "Prefix: : <http://example.org/r#>
Ontology: <http://example.org/rows>
Datatype: D1
  Annotations: rdfs:label \"d\"@en
  EquivalentTo: Annotations: rdfs:comment \"def\" string[length 5, minLength 1, maxLength 9, pattern \"a*\"] or (not integer and {1, 2.5, 1.5e3f, \"x\"})
Datatype: D2
  EquivalentTo: decimal[<= 1.5, < 2, >= -1.0, > -2]
Datatype: D3
  EquivalentTo: rdf:PlainLiteral[langRange \"en\"]
Class: A
  SubClassOf: B that not r some C and r only {i1, i2}
  SubClassOf: r value i1 and r Self and inverse r min 2 C and r max 3 and r exactly 1 (C or B)
  SubClassOf: d some float, d only not (D1), d value 3.5, d min 1 D2, d max 2, d exactly 1 decimal
  EquivalentTo: not (B and C)
  DisjointWith: Annotations: rdfs:comment \"dw\" B
  HasKey: r, d
ObjectProperty: r
  Characteristics: Symmetric
  SubPropertyOf: inverse s
ObjectProperty: s
DataProperty: d
  Range: integer[> 0]
Class: B
Class: C
Individual: i1
  Facts: not d \"x\"@en, d 1.5f
  Annotations: Annotations: rdfs:comment \"nested\" rdfs:label \"i\"
Individual: i2
EquivalentClasses: A, B, C
DisjointClasses: A, B
"

/-- An IRI in the namespace of `rowsDoc`. -/
def rx (l : Text) : IRI := omn! "http://example.org/r#" ++ l

/-! ## Abbreviated display of functional-style text

Expected results are written with prefixed names (`:A`, `xsd:integer`) for readability:
`abbrevText` rewrites every `<iri>` of a printed functional-style text to `p:local` when a
prefix namespace is a prefix of the IRI and the rest is a `PN_LOCAL`. -/

/-- `p:local` for an IRI if some prefix fits, else `<iri>`. -/
def abbrevIRI (ps : List (Text × Text)) (i : Text) : Text :=
  match ps.find? (fun pn => pn.2.isPrefixOf i && isPNLocal (i.drop pn.2.length)) with
  | some (p, ns) => p ++ i.drop ns.length
  | none => [60] ++ i ++ [62]

/-- Rewrite every `<...>` of a text (fuel: the length of the text). -/
def abbrevAux (ps : List (Text × Text)) : Nat → Text → Text
  | 0, t => t
  | _ + 1, [] => []
  | f + 1, 60 :: rest =>
    match spanP (· != 62) rest with
    | (body, 62 :: r) => abbrevIRI ps body ++ abbrevAux ps f r
    | _ => 60 :: abbrevAux ps f rest
  | f + 1, c :: rest => c :: abbrevAux ps f rest

/-- The fixed prefixes and a document prefix list, for display. -/
def displayPrefixes (ps : List (Text × Text)) : List (Text × Text) := ps ++ fixedPrefixes

/-- Abbreviated functional-style text of an axiom. -/
def Axiom.show (ps : List (Text × Text)) (a : Axiom) : Text :=
  let t := a.print
  abbrevAux (displayPrefixes ps) t.length t

/-- Abbreviated functional-style texts of the axioms of an ontology (with its own prefixes). -/
def Ontology.shows (o : Ontology) : List Text := o.axioms.map (Axiom.show o.prefixes)

/-- Fresh names for the reverse mapping (§4.3). -/
def freshName (n : Nat) : IRI := omn! "http://example.org/fresh#X" ++ natText n

end Owl2Verify.SemWeb.Full.OwlManchester
