import Owl2Verify.SemWeb.Full.ActivityStreams.Vocab
/-!
# Activity Vocabulary: checks of the tables against the text

Each theorem compares two statements of the documents (a table row against a sentence, the
Vocabulary against the Core document, or the published text against the errata). The expected
values are read from the documents, as cited in each doc comment.
-/
namespace Owl2Verify.SemWeb.Full.ActivityStreams

/-- Vocab 2 and 3: 54 types; Vocab 4: 62 property terms (`id` and `type` included). -/
theorem counts : allCls.length = 54 ∧ allTerms.length = 62 := by decide

/-- Every URI of a type is the namespace followed by its name (Vocab 2: "Base URI"). -/
theorem cls_uris : allCls.all (fun c => (clsInfo c).uri == asNs ++ c.key) = true := by decide

/-- Every property URI is the namespace followed by its name, except `id` and `type`, whose "URI"
rows read `@id` and `@type`. -/
theorem term_uris :
    (allTerms.filter (fun t => (termInfo t).uri != asNs ++ t.key)) = [.id, .type] ∧
      (termInfo .id).uri = "@id" ∧ (termInfo .type).uri = "@type" := by decide

/-- The fuel of `supers` is enough: one more step adds nothing. -/
theorem supers_fuel_enough : allCls.all (fun c => supersN 9 c == supersN 8 c) = true := by decide

/-- Core 4: "Every JSON object in an Activity Streams 2.0 document is either an Object or a Link.
All other types defined in the Activity Vocabulary ... are derived from these two base types." -/
theorem every_type_object_or_link :
    allCls.all (fun c => subClassOf c .Object != subClassOf c .Link) = true := by decide

/-- Core 4.2: "the Link and Object types are disjoint from one another"; Vocab 2: Object
"Disjoint With: Link" and Link "Disjoint With: Object". -/
theorem object_link_disjoint :
    (clsInfo .Object).disjoint = [.Link] ∧ (clsInfo .Link).disjoint = [.Object] ∧
      disjointCls .Note .Mention = true ∧ disjointCls .Note .Image = false := by decide

/-- The only Link type besides Link is Mention (Core 4: "see Mention for instance"). -/
theorem link_types : allCls.filter Cls.isLinkType = [.Link, .Mention] := by decide

/-- The "Inherits all properties from X" sentence names exactly the "Extends" types, for every
type that has an "Extends" row. -/
theorem inherits_eq_extends :
    allCls.all (fun c => (clsInfo c).inherits == (clsInfo c).ext) = true := by decide

/-- Core 4.6.1: "The OrderedCollectionPage type extends from both CollectionPage and
OrderedCollection". -/
theorem ordered_page_two_parents :
    subClassOf .OrderedCollectionPage .CollectionPage = true ∧
      subClassOf .OrderedCollectionPage .OrderedCollection = true ∧
      subClassOf .OrderedCollection .CollectionPage = false := by decide

/-- Core 4: the eight core types are the types of Vocab Section 2. -/
theorem core_types_section2 :
    allCls.filter (fun c => (clsInfo c).sec == "2") = coreTypes := by decide

/-- Core 4.3: the five actor types are the types of Vocab Section 3.2. -/
theorem actor_types_section32 :
    allCls.filter (fun c => (clsInfo c).sec == "3.2") = actorTypes := by decide

/-- Vocab 3.1: "All Activity Types inherit the properties of the base Activity type", and
Question, Arrive and Travel are IntransitiveActivity types. -/
theorem activity_types :
    (allCls.filter (fun c => (clsInfo c).sec == "3.1")).all (subClassOf · .Activity) = true ∧
      (allCls.filter (fun c => subClassOf c .IntransitiveActivity)) =
        [.IntransitiveActivity, .Arrive, .Travel, .Question] := by decide

/-- Every property listed for a type (with inheritance) has a "Domain" that admits the type. -/
theorem listed_within_domain :
    allCls.all (fun c => (listedProps c).all (domainApplies c)) = true := by decide

/-- The converse holds except for `id`, `type`, `altitude`, `attributedTo` and `object`: these are
admitted by the "Domain" row on types whose "Properties" rows do not list them. -/
theorem domain_within_listed :
    allCls.all (fun c => allTerms.all (fun t =>
      [Term.id, .type, .altitude, .attributedTo, .object].contains t || !domainApplies c t ||
        (listedProps c).contains t)) = true := by decide

/-- Errata (Vocab): "Unlike latitude and longitude, the domain of the altitude term is the Object
type. The altitude term should be included in the list of properties of an Object." -/
theorem altitude_domain_vs_list :
    (termInfo .altitude).domain = [.Object] ∧ (listedProps .Object).contains .altitude = false ∧
      (listedProps .Place).contains .altitude = true := by decide

/-- Errata (Vocab): "The domain of the attributedTo property is both Link and Object.
attributedTo should be included in the list of properties of a Link." -/
theorem attributedTo_link :
    domainApplies .Link .attributedTo = true ∧ (listedProps .Link).contains .attributedTo = false := by
  decide

/-- Core 4.5 "IntransitiveActivity objects do not have an object property" and the
IntransitiveActivity row ("except object") against the `object` Domain row ("Activity |
Relationship"), which admits every Activity. -/
theorem intransitive_object :
    (listedProps .IntransitiveActivity).contains .object = false ∧
      (listedProps .Question).contains .object = false ∧
      domainApplies .IntransitiveActivity .object = true := by decide

/-- Vocab 4 "Subproperty Of": `actor` is the only sub-property, of `attributedTo`
("For instance, actor is a subproperty of attributedTo"). -/
theorem subproperties :
    allTerms.filter (fun t => !(termInfo t).subOf.isEmpty) = [.actor] ∧
      superTerms .actor = [.actor, .attributedTo] := by decide

/-- Vocab 4: the functional properties (rows "Functional: True"); `formerType` is the only row
reading "Functional: False". -/
theorem functional_terms :
    allTerms.filter Term.functional =
      [.id, .current, .first, .last, .next, .prev, .replies, .accuracy, .altitude, .duration,
       .height, .href, .hreflang, .partOf, .latitude, .longitude, .mediaType, .endTime, .published,
       .startTime, .radius, .startIndex, .totalItems, .units, .updated, .width, .subject, .describes,
       .deleted] ∧
    allTerms.filter (fun t => (termInfo t).functional == some false) = [.formerType] := by decide

/-- Core 4.1 against Vocab Object: the same properties, the Core list adding the map forms
`contentMap`, `nameMap`, `summaryMap` (Core 4.7). -/
theorem core41_vs_vocab :
    ((clsInfo .Object).listed.map Term.key).all (core41ObjectTerms.contains ·) = true ∧
      core41ObjectTerms.filter (fun s => !((clsInfo .Object).listed.map Term.key).contains s) =
        ["contentMap", "nameMap", "summaryMap"] := by decide

/-- Core 4.2 against Vocab Link: the Core list lacks `preview` (errata), the Vocab row lacks `id`;
the errata list adds `nameMap`, `preview` and `attributedTo`. -/
theorem core42_vs_vocab :
    ((clsInfo .Link).listed.map Term.key).filter (fun s => !core42LinkTerms.contains s) = ["preview"] ∧
      core42LinkTerms.filter (fun s => !((clsInfo .Link).listed.map Term.key).contains s) = ["id"] ∧
      core42LinkTermsErrata.filter (fun s => !core42LinkTerms.contains s) =
        ["nameMap", "preview", "attributedTo"] := by decide

/-- Core 4.4, 4.6 and 4.6.1 list the same properties as the Vocab rows (as sets). -/
theorem core44_46_vs_vocab :
    core44ActivityTerms.all ((clsInfo .Activity).listed.contains ·) = true ∧
      (clsInfo .Activity).listed.all (core44ActivityTerms.contains ·) = true ∧
      core46CollectionTerms.all ((clsInfo .Collection).listed.contains ·) = true ∧
      (clsInfo .Collection).listed.all (core46CollectionTerms.contains ·) = true ∧
      (clsInfo .CollectionPage).listed = core461PageTerms ∧
      (clsInfo .OrderedCollectionPage).listed = [.startIndex] := by decide

/-- Errata (Vocab units): "Due to a formatting error, some of these values are shown with an
incorrect leading space character." Five literals of the published row start with a space. -/
theorem units_published_spaces :
    (termInfo .units).range =
      [.unitLit "cm", .unitLit " feet", .unitLit " inches", .unitLit " km", .unitLit " m",
       .unitLit " miles", .anyURI] ∧
    (termInfo .units).range ≠ unitsErrata := by decide

/-- Vocab `accuracy` range "xsd:float [>= 0.0f, <= 100.0f]" and `radius` "xsd:float [>= 0.0f]". -/
theorem float_bounds :
    (termInfo .accuracy).range = [.float (some ⟨0, 1⟩) (some ⟨1000, 1⟩)] ∧
      (termInfo .radius).range = [.float (some ⟨0, 1⟩) none] := by decide

/-- `orderedItems` is not a property of the vocabulary (Core 4.6 uses it as the JSON form of
ordered items; the context maps it to `as:items`, see `Context`). -/
theorem no_orderedItems_term : Term.ofName "orderedItems" = none := by decide

end Owl2Verify.SemWeb.Full.ActivityStreams
