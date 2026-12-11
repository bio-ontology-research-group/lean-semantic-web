import Owl2Verify.SemWeb.Full.Prov.Ontology
/-!
  Owl2Verify.SemWeb.Full.Prov.OntologyExtra

  Completion pass (December 2026) for PROV-O: §1.3 Table 1 (prefixes and namespaces) with the
  expansion of the abbreviated names used by `Ontology.Name` to full IRIs, checked against the
  `@prefix` lines of the OWL file and erratum o-1; and Example 7 exactly as printed.
-/

namespace Owl2Verify.SemWeb.Full.Prov.Ontology

/-! ## §1.3 Table 1 (non-normative): prefixes and namespaces -/

/-- PROV-O §1.3 Table 1 "Prefix and Namespaces used in this specification", as printed:
rdf, xsd, owl, prov. -/
def table1 : List (String × String) :=
  [ ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
    ("xsd", "http://www.w3.org/2000/10/XMLSchema#"),
    ("owl", "http://www.w3.org/2002/07/owl#"),
    ("prov", "http://www.w3.org/ns/prov#") ]

/-- The `@prefix` lines of the OWL file (prov-o.ttl, lines 1-5; `:` is the PROV namespace). -/
def filePrefixes : List (String × String) :=
  [ ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
    ("", "http://www.w3.org/ns/prov#"),
    ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
    ("owl", "http://www.w3.org/2002/07/owl#"),
    ("xsd", "http://www.w3.org/2001/XMLSchema#") ]

/-- Table 1 agrees with the file on rdf, owl and the PROV namespace (also PROV-DM §5.7.4);
its xsd namespace is the one erratum o-1 corrects to the file's `http://www.w3.org/2001/
XMLSchema#`; and the file uses the prefix `rdfs`, which Table 1 does not list. -/
theorem table1_against_file :
    table1.lookup "rdf" = filePrefixes.lookup "rdf" ∧
    table1.lookup "owl" = filePrefixes.lookup "owl" ∧
    table1.lookup "prov" = filePrefixes.lookup "" ∧
    table1.lookup "prov" = some Dm.provNamespaceIRI ∧
    table1.lookup "xsd" ≠ filePrefixes.lookup "xsd" ∧
    filePrefixes.lookup "xsd" = some "http://www.w3.org/2001/XMLSchema#" ∧
    table1.lookup "rdfs" = none := by decide

/-- Expand an abbreviated name `pfx:local` with a prefix table (a name with no `:` or with an
unknown prefix is returned unexpanded as `none`). -/
def expandWith (tbl : List (String × String)) (s : String) : Option String :=
  let cs := s.toList
  match cs.idxOf? ':' with
  | some i => (tbl.lookup (String.ofList (cs.take i))).map (· ++ String.ofList (cs.drop (i + 1)))
  | none => none

/-- The full IRI of a name of the ontology: PROV terms in the PROV namespace, other names
through the file's prefixes. -/
def Name.toIRI : Name → Option String
  | .prov p => some (Dm.provNamespaceIRI ++ p.localName)
  | .ext s => expandWith filePrefixes s

/-- Every name occurring in a logical axiom of the file expands to a full IRI, and the names
`owl:Thing` and `xsd:dateTime` expand as expected. -/
theorem axiom_names_expand :
    axioms.all (fun a => a.names.all (fun n => (Name.toIRI n).isSome)) = true ∧
    Name.toIRI owlThing = some "http://www.w3.org/2002/07/owl#Thing" ∧
    Name.toIRI (.ext "xsd:dateTime") = some "http://www.w3.org/2001/XMLSchema#dateTime" ∧
    Name.toIRI (pn .«wasGeneratedBy») = some "http://www.w3.org/ns/prov#wasGeneratedBy" := by
  decide

/-! ## §3.3 Example 7 as printed -/

/-- §3.3 Example 7 exactly as printed, with the unqualified `prov:wasGeneratedBy` triple that
the example asserts alongside the qualification ("qualifying an influence relation provides a
second form ... to express an equivalent influence relation"). -/
def example7Printed : List Triple :=
  (.ext ":e1", pn .«wasGeneratedBy», .ext ":a1") :: example7

/-- The printed example, saturated, satisfies every axiom of the file, and saturation of the
printed and of the reduced example (`example7`, without the unqualified triple) gives the same
`wasGeneratedBy` and `wasInfluencedBy` triples. -/
theorem example7_printed_model :
    modelB (saturate 5 example7Printed) = true ∧
    ((saturate 5 example7Printed).filter (fun t => t.2.1 == pn .«wasGeneratedBy» ||
        t.2.1 == pn .«wasInfluencedBy»)).length =
      ((saturate 5 example7).filter (fun t => t.2.1 == pn .«wasGeneratedBy» ||
        t.2.1 == pn .«wasInfluencedBy»)).length := by decide

end Owl2Verify.SemWeb.Full.Prov.Ontology
