# Hand check of two observations flagged by the automatic second check, 14 December 2026

The automatic check of the minor observations (Qwen) marked three as "possibly more serious".
Two of them were checked by hand against the saved specification text and, for HTML+RDFa, on
three RDFa processors. Both stay narrow.

## HTML+RDFa 1.1, section 3.4 (`html-rdfa` observation 4)

- Rule (normative prose): "All active namespaces declared via @xmlns, @xmlns:, and @prefix MUST be
  placed in each top-level element in the generated XMLLiteral, taking care to not overwrite
  pre-existing namespace values."
- Conflict: "The markup above SHOULD produce the following triple", followed by Example 4, which
  keeps only the SVG default namespace, and the sentence "Since the ex and rdf namespaces are not
  used in either rect element, they are not preserved in the XMLLiteral." Example 6 likewise keeps
  only `fb`, and also drops the text "The User" from `fb:user`.
- Status: section 2 makes "all authoring guidelines, diagrams, examples, and notes" non-normative,
  so the MUST governs; the SHOULD sentence points at a non-normative example.
- Test: Examples 3 and 5 of the specification as HTML documents
  (`semweb_ext/newdefects/new-map-rules/cases/xmllit-ns-ex3.html`, `xmllit-ns-ex5.html`), run on
  pyRdfa3 3.6.5, rdfa-streaming-parser 3.1.0 and rdf-rdfa 3.3.0 (outputs `RDFA-XMLLIT-*.txt`).
  All three place `xmlns:ex` and `xmlns:rdf` on every top-level element, as the MUST says, and
  all three keep "The User". No processor follows Example 4 or Example 6.
- Side observation: rdf-rdfa writes the SVG `rect` elements with
  `xmlns='http://www.w3.org/1999/xhtml'` instead of the SVG namespace, unlike the other two; that
  is a processor bug, not a specification defect.
- Verdict: CONFIRMED-NARROW (the examples contradict the normative rule); impact FOLLOWS-TEXT.

## LinkML Part 2, Instance Accessor Syntax (`linkml` observation 9)

- Rule: "if the path extension is [<key>] then r must be an InstanceOfCollection, and the value is
  equals to the member of that list that has a slot with the role of identifier whose value is
  <key>".
- Conflict: the example "i.relationships[0].related_to == Person&"SSN:456"" uses a position, and
  `FamilialRelationship` in the Combined Example has no identifier slot. The neighbouring example
  "i.height.unit == String^"cm"" also disagrees with the instance, where the unit is
  `UnitCode["cm"]`, and the rule uses an undefined `r`.
- Other parts use the key reading consistently (`m.prefixes[prefix]`, `m.slots[s]`,
  `c.attributes[s]` in Part 4), and no implementation of the path syntax exists in linkml or
  linkml-runtime (see NLML-2), so nothing can diverge in practice.
- Verdict: CONFIRMED-NARROW (examples contradict the rule, intended reading clear from the rest).

The third flagged observation (SSSOM rounding of negative ties) was not checked by hand.
