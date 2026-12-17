# Hand review of open possible flaws, 15 December 2026

Scope: every possible flaw still listed as "under consideration" on the website for nine
specifications (114 entries). Each entry was read against the saved specification text
(`semweb-audit-scratch/full/<spec>/src/`). Verdicts:

- **holds**: the passage says what the entry claims, and the problem is real (all minor).
- **not a flaw**: the text is fine, the issue is a design choice, or the difference has no effect.
- **not shown**: the entry is a suspicion that the saved material cannot confirm.

## Summary

| Specification | Entries | Holds | Not a flaw / not shown |
|---|---|---|---|
| BFO 2020 | 6 | 3 | 3 (4, 5, 6) |
| DOL 1.0 | 10 | 10 | 0 |
| FHIR RDF | 14 | 14 | 0 |
| LinkML | 22 | 22 | 0 |
| OBO flat file 1.4 | 22 | 19 | 3 (29, 33, 38) |
| OBO Graphs | 12 | 11 | 1 (6) |
| RDF 1.2 concrete syntaxes | 10 | 10 | 0 |
| Schema.org | 10 | 7 | 3 (1, 2, 10) |
| SHACL 1.2 | 8 | 8 | 0 |
| **Total** | **114** | **104** | **10** |

## Entries that do not hold

- BFO 4: the axiom comment [vgn-1] explains a design choice (a predicate `entity`); the text is consistent. Not a flaw.
- BFO 5: `(rdf-type c i)` with the class first is a naming convention of the CLIF files, consistently used. Not a flaw.
- BFO 6: model.cl is dated 2026/10/05, the axiom files 2026/10/06. A one-day gap does not show the model is out of date. Not shown.
- OBO flat file 29: the 5.2.2 example lists the intersection operands in the other order; intersection is commutative, so the result is the same. Not a flaw.
- OBO flat file 33: the GO guide (a separate, older document) writes labels with @en; the specification itself is consistent. Not a flaw in the specification.
- OBO flat file 38: "an EquivalenceAxiom ... is not a DAG" follows if equivalence is read as two SubClassOf axioms, which the note says. Not a flaw.
- OBO Graphs 6: four OWL axiom forms map to the same edge shape by design (the mapping is lossy); the document does not claim round-tripping. Not a flaw.
- Schema.org 1: the page says 19 data types, a count of the vocabulary file gives 17 (7 typed DataType plus subclasses); how schema.org counts is not stated. Not shown.
- Schema.org 2: `typeof="Product"` with `vocab` gives the same triples as the absolute type, as the entry itself notes. Not a flaw.
- Schema.org 10: the developers page calls the OWL file "an approximation" and "not authoritative"; the difference from the data model is declared. Not a flaw.

## Entries that hold and touch normative text

All 104 stay minor on reading. These are in normative clauses and would merit a test or a
second look before deciding whether they are defects in normative text:

- DOL 15: QualifiedOMS prose says the change of context is local, the formula returns the inner context.
- DOL 13: TranslationOMS result written `(Σ'', ...)` where the environment Γ'' is meant.
- FHIR RDF 8 and 18: fhir.shex declares `<xhtml> CLOSED { }` and has no `fhir:_` predicates, so Narrative and modifier-extension data written as the page prescribes fail the schema.
- OBO flat file 28: the 7.3 GCI table maps ObjectAllValuesFrom to an ObjectSomeValuesFrom GCI.
- LinkML 15: the TypeDefinition rule requires an XSD mapping, which three default types (objectidentifier, nodeidentifier, date_or_datetime) do not have.
- SHACL 1.2 1: sh:ShapeClass works only if the SHACL vocabulary's subclass triples are in the shapes graph; the text only recommends `owl:imports sh:`.

## Further slips found while checking (not yet in any list)

- LinkML Part 2: `Path := VariableName [ PathComponent ]` allows at most one component; the text says "zero or more".
- OBO flat file 4.4.2: the has-subclass row adds `is_a(Prefix:A) ∈ Frame[B]` (A and B swapped against the precondition); the genus-differentia rows write `X:B` for `Prefix:B`; two sections are numbered 4.4.
- OBO Graphs README-owlmapping: the allValuesFromEdges example uses `sub:` where edges use `subj:`.
- RDF/XML 6.2.11: `u:=iri(identifier:=e.rdf-term)` for the rdf:type attribute (the attribute's value is meant), next to the "following triple is e.parent.graph" slip already listed.
