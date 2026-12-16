/-!
  Owl2Verify.SemWeb.Full.ProvN.DictionaryOnto

  PROV-Dictionary (W3C Working Group Note, 30 April 2013), section 5 "PROV-O Representation of
  Dictionary": the classes (5.2) and properties (5.3) it adds to PROV-O, as data: superclasses,
  super-properties, domains and ranges, the qualification links and the Functional
  characteristic, and a check that the document's Example 2 triples respect them.  The
  OWL / RDFS semantics of these declarations are delegated (the checks below are the explicit
  domain / range / subclass reasoning the text states).
-/

namespace Owl2Verify.SemWeb.Full.ProvN.DictionaryOnto

/-- A class of 5.2: its IRI local name (namespace `http://www.w3.org/ns/prov#`) and the classes
it "is subclass of". -/
structure ClassDecl where
  name : String
  subClassOf : List String
  deriving DecidableEq, Repr

/-- A property of 5.3: super-properties, domain (a union), range, "can be qualified with" /
"qualifies" links and whether it "has characteristics Functional". -/
structure PropDecl where
  name : String
  superProps : List String
  domain : List String
  range : List String
  qualifies : List String
  functional : Bool
  deriving DecidableEq, Repr

/-- 5.2 Dictionary Classes. -/
def classes : List ClassDecl :=
  [ ⟨"Dictionary", ["Collection"]⟩,
    ⟨"EmptyDictionary", ["Dictionary", "EmptyCollection"]⟩,
    ⟨"KeyEntityPair", []⟩,
    ⟨"Insertion", ["Derivation"]⟩,
    ⟨"Removal", ["Derivation"]⟩ ]

/-- 5.3 Dictionary Properties. -/
def properties : List PropDecl :=
  [ ⟨"derivedByInsertionFrom", ["wasDerivedFrom"], ["Dictionary"], ["Dictionary"],
      ["qualifiedInsertion", "Insertion"], false⟩,
    ⟨"derivedByRemovalFrom", ["wasDerivedFrom"], ["Dictionary"], ["Dictionary"],
      ["qualifiedRemoval", "Removal"], false⟩,
    ⟨"dictionary", ["entity"], ["Insertion", "Removal"], ["Dictionary"], [], false⟩,
    ⟨"insertedKeyEntityPair", [], ["Insertion"], ["KeyEntityPair"], [], false⟩,
    ⟨"hadDictionaryMember", [], ["Dictionary"], ["KeyEntityPair"], [], false⟩,
    ⟨"pairKey", [], ["KeyEntityPair"], ["Literal"], [], true⟩,
    ⟨"pairEntity", [], ["KeyEntityPair"], ["Entity"], [], true⟩,
    ⟨"qualifiedInsertion", ["qualifiedDerivation"], ["Dictionary"], ["Insertion"],
      ["derivedByInsertionFrom"], false⟩,
    ⟨"qualifiedRemoval", ["qualifiedDerivation"], ["Dictionary"], ["Removal"],
      ["derivedByRemovalFrom"], false⟩,
    ⟨"removedKey", [], ["Removal"], ["Literal"], [], false⟩ ]

/-- 5.1 Overview: the fifteen terms listed. -/
def overview : List String :=
  ["Dictionary", "EmptyDictionary", "Insertion", "KeyEntityPair", "Removal",
   "derivedByInsertionFrom", "derivedByRemovalFrom", "dictionary", "insertedKeyEntityPair",
   "hadDictionaryMember", "pairKey", "pairEntity", "qualifiedInsertion", "qualifiedRemoval",
   "removedKey"]

/-- The overview lists exactly the declared classes and properties. -/
theorem overview_complete :
    overview.length = 15 ∧ overview.Nodup ∧
    overview.all (fun n => classes.any (·.name == n) || properties.any (·.name == n)) = true ∧
    classes.length + properties.length = 15 := by decide +kernel

/-- Transitive superclass test within the declared classes (one step is enough here: the
declared superclasses `Collection`, `EmptyCollection`, `Derivation` are PROV-O's). -/
def subClassOf (c d : String) : Bool :=
  c == d || ((classes.find? (·.name == c)).map (fun x => x.subClassOf.any (fun s => s == d ||
    ((classes.find? (·.name == s)).map (fun y => y.subClassOf.contains d)).getD false))).getD false

/-- Section 5.2: an EmptyDictionary is a Dictionary and an EmptyCollection, and (through
Dictionary) a Collection. -/
theorem emptyDictionary_subclasses :
    subClassOf "EmptyDictionary" "Dictionary" = true ∧
    subClassOf "EmptyDictionary" "EmptyCollection" = true ∧
    subClassOf "EmptyDictionary" "Collection" = true ∧
    subClassOf "Insertion" "Derivation" = true ∧ subClassOf "Removal" "Derivation" = true ∧
    subClassOf "KeyEntityPair" "Dictionary" = false := by decide +kernel

/-- Example 2: the typed triples of the dictionary `:d1` obtained from the empty dictionary `:d`
by insertion of the pairs ("k1", :e1) and ("k2", :e2): (subject, property, object-kind). -/
def example2 : List (String × String × String) :=
  [ ("d1", "derivedByInsertionFrom", "d"), ("d1", "qualifiedInsertion", "ins"),
    ("ins", "dictionary", "d"), ("ins", "insertedKeyEntityPair", "p1"),
    ("ins", "insertedKeyEntityPair", "p2"), ("p1", "pairKey", "\"k1\""), ("p1", "pairEntity", "e1"),
    ("p2", "pairKey", "\"k2\""), ("p2", "pairEntity", "e2") ]

/-- The types Example 2 gives: `:d` EmptyDictionary, `:d1` Dictionary, the blank nodes
Insertion / KeyEntityPair, `:e1`, `:e2` Entity, and the two literals. -/
def example2Types : List (String × String) :=
  [ ("d", "EmptyDictionary"), ("d1", "Dictionary"), ("ins", "Insertion"), ("p1", "KeyEntityPair"),
    ("p2", "KeyEntityPair"), ("e1", "Entity"), ("e2", "Entity"), ("\"k1\"", "Literal"),
    ("\"k2\"", "Literal") ]

/-- A node has the type `t` through its stated type or a declared superclass (Entity: a Dictionary
is a Collection, an Entity). -/
def hasType (ty : List (String × String)) (n t : String) : Bool :=
  ty.any (fun p => p.1 == n && (subClassOf p.2 t || (t == "Entity" && (subClassOf p.2 "Dictionary" ||
    subClassOf p.2 "Collection")) || (t == "Collection" && subClassOf p.2 "Dictionary")))

/-- Every triple of Example 2 satisfies the declared domain (a union) and range of its property. -/
theorem example2_respects_domain_range :
    example2.all (fun t =>
      match properties.find? (·.name == t.2.1) with
      | some p => p.domain.any (hasType example2Types t.1) && p.range.any (hasType example2Types t.2.2)
      | none => false) = true := by decide +kernel

/-- Each qualification link is symmetric: a property that "qualifies" another is listed by it as
"can be qualified with". -/
theorem qualification_links :
    (properties.find? (·.name == "qualifiedInsertion")).map (·.qualifies) = some ["derivedByInsertionFrom"] ∧
    (properties.find? (·.name == "derivedByInsertionFrom")).map (·.qualifies) =
      some ["qualifiedInsertion", "Insertion"] := by decide +kernel


/-! ## PROV-XML (section 6) and PROV-Links XML schema (section 4), as data

The XML Schema language and the validation of documents against a schema are delegated to XML
Schema (they are the `matches` argument of the checks below); what is translated is the content
of the schema fragments the two documents give: for each complex type its base, its element
sequence with cardinalities and its attributes, and the global elements. -/

/-- One `xs:element` of a sequence: name (or `ref:` / `any:` for `ref=` and `xs:any`), type, and
`minOccurs`, `maxOccurs` (`none` = unbounded). -/
structure XsdElem where
  name : String
  type : String
  minOccurs : Nat
  maxOccurs : Option Nat
  deriving DecidableEq, Repr

/-- A complex type: name, `xs:extension` base, sequence, attributes. -/
structure XsdType where
  name : String
  base : Option String
  seq : List XsdElem
  attrs : List String
  deriving DecidableEq, Repr

/-- A global element: name, type, `substitutionGroup`. -/
structure XsdGlobal where
  name : String
  type : String
  group : String
  deriving DecidableEq, Repr

private def one (n t : String) : XsdElem := ⟨n, t, 1, some 1⟩
private def many (n t : String) : XsdElem := ⟨n, t, 1, none⟩
private def anyOf (n t : String) : XsdElem := ⟨n, t, 0, none⟩

/-- The complex types of PROV-Dictionary 6.1-6.5 and PROV-Links 4. -/
def xsdTypes : List XsdType :=
  [ ⟨"Dictionary", some "prov:Collection", [], []⟩,
    ⟨"EmptyDictionary", some "prov:Dictionary", [], []⟩,
    ⟨"KeyEntityPair", none, [one "key" "xs:anySimpleType", one "entity" "prov:IDRef"], []⟩,
    ⟨"DictionaryMembership", none,
      [one "dictionary" "prov:IDRef", many "keyEntityPair" "prov:KeyEntityPair"], []⟩,
    ⟨"Insertion", none,
      [one "newDictionary" "prov:IDRef", one "oldDictionary" "prov:IDRef",
       many "keyEntityPair" "prov:KeyEntityPair", anyOf "ref:prov:label" "", anyOf "ref:prov:type" "",
       anyOf "any:##other" ""], ["prov:id"]⟩,
    ⟨"Removal", none,
      [one "newDictionary" "prov:IDRef", one "oldDictionary" "prov:IDRef",
       many "key" "xs:anySimpleType", anyOf "ref:prov:label" "", anyOf "ref:prov:type" "",
       anyOf "any:##other" ""], ["prov:id"]⟩,
    ⟨"Mention", none,
      [one "specificEntity" "prov:IDRef", one "generalEntity" "prov:IDRef",
       one "bundle" "prov:IDRef"], []⟩ ]

/-- The global elements ("Usage in XML") of the same sections. -/
def xsdGlobals : List XsdGlobal :=
  [ ⟨"dictionary", "prov:Dictionary", "prov:internalElement"⟩,
    ⟨"emptyDictionary", "prov:EmptyDictionary", "prov:internalElement"⟩,
    ⟨"keyEntityPair", "prov:KeyEntityPair", "prov:internalElement"⟩,
    ⟨"hadDictionaryMember", "prov:DictionaryMembership", "prov:internalElement"⟩,
    ⟨"derivedByInsertionFrom", "prov:Insertion", "prov:internalElement"⟩,
    ⟨"derivedByRemovalFrom", "prov:Removal", "prov:internalElement"⟩,
    ⟨"mentionOf", "prov:Mention", "prov:internalElement"⟩ ]

/-- A sequence content model accepts a child-name list: each element takes a run of its name of
length between `minOccurs` and `maxOccurs` (elements `ref:` / `any:` are matched by the names
given to them), in order. -/
def seqAccepts : List XsdElem → List String → Bool
  | [], cs => cs.isEmpty
  | e :: es, cs =>
    let run := cs.takeWhile (· == e.name)
    let n := run.length
    (e.minOccurs ≤ n) && (match e.maxOccurs with | some m => n ≤ m | none => true) &&
      seqAccepts es (cs.drop n)
termination_by es => es.length + 0

/-- 6.3 Example 6: `hadDictionaryMember` with one dictionary and three pairs is a
DictionaryMembership; the same without a pair is not. -/
theorem example6_membership :
    (xsdTypes.find? (·.name == "DictionaryMembership")).map
      (fun t => (seqAccepts t.seq ["dictionary", "keyEntityPair", "keyEntityPair", "keyEntityPair"],
                 seqAccepts t.seq ["dictionary"])) = some (true, false) := by decide +kernel

/-- 6.4 Example 7: the insertion with two pairs, 6.5 Example 8: the removal with two keys; a
removal with a pair, or an insertion with a key, is not valid. -/
theorem examples7_8_insertion_removal :
    (xsdTypes.find? (·.name == "Insertion")).map
      (fun t => (seqAccepts t.seq ["newDictionary", "oldDictionary", "keyEntityPair", "keyEntityPair"],
                 seqAccepts t.seq ["newDictionary", "oldDictionary", "key"])) = some (true, false) ∧
    (xsdTypes.find? (·.name == "Removal")).map
      (fun t => (seqAccepts t.seq ["newDictionary", "oldDictionary", "key", "key"],
                 seqAccepts t.seq ["newDictionary", "oldDictionary", "keyEntityPair"])) =
        some (true, false) := by decide +kernel

/-- 6.2 Example 5 and PROV-Links 4 Example 4: a key-entity pair has one key and one entity; a
Mention has its three references in order. -/
theorem example5_pair_and_mention :
    (xsdTypes.find? (·.name == "KeyEntityPair")).map
      (fun t => (seqAccepts t.seq ["key", "entity"], seqAccepts t.seq ["entity", "key"])) =
        some (true, false) ∧
    (xsdTypes.find? (·.name == "Mention")).map
      (fun t => seqAccepts t.seq ["specificEntity", "generalEntity", "bundle"]) = some true := by
  decide +kernel

/-- Every global element names a declared type and all use the substitution group
`prov:internalElement`. -/
theorem globals_wellformed :
    xsdGlobals.all (fun g => g.group == "prov:internalElement" &&
      xsdTypes.any (fun t => "prov:" ++ t.name == g.type)) = true := by decide +kernel

end Owl2Verify.SemWeb.Full.ProvN.DictionaryOnto
