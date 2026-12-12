import Owl2Verify.SemWeb.Full.Rml.Graph
import Owl2Verify.SemWeb.Full.Rml.Toy

/-!
  Owl2Verify.SemWeb.Full.Rml.Original

  Part 13: comparison with the original RML specification (rml.io, "RDF Mapping Language (RML)",
  Unofficial Draft 20 June 2024, v1.1.2), which uses three namespaces: `rml:` =
  `http://semweb.mmlab.be/ns/rml#`, `ql:` = `http://semweb.mmlab.be/ns/ql#` and R2RML's `rr:`.
  The original is NOT translated in full; this file records its §10 vocabulary index, maps it to
  the RML-Core / RML-IO vocabulary, and runs the original's §3.1 CSV example after migration.
-/

namespace Owl2Verify.SemWeb.Full.Rml.Original

open Owl2Verify.SemWeb.Full.Rml Owl2Verify.SemWeb.Full.Rml.Toy

def oldRml (l : String) : String := "http://semweb.mmlab.be/ns/rml#" ++ l
def ql (l : String) : String := "http://semweb.mmlab.be/ns/ql#" ++ l
def rr (l : String) : String := "http://www.w3.org/ns/r2rml#" ++ l

/-- Original §10.1 classes, §10.2 properties, §10.3 other terms (IRIs as listed).  The JSONPath and
    XPath terms are listed as `rml:JSONPath` / `rml:XPath` in §10.3 but used as `ql:JSONPath` /
    `ql:XPath` (and `ql:CSV`) in every example; both spellings are kept. -/
def originalVocabulary : List String :=
  [ oldRml "BaseSource", rr "GraphMap", rr "Join", oldRml "LanguageMap", oldRml "LogicalSource",
    rr "ObjectMap", rr "PredicateMap", rr "PredicateObjectMap", oldRml "referenceFormulation",
    rr "RefObjectMap", rr "SubjectMap", rr "TermMap", rr "TriplesMap" ] ++
  [ rr "child", rr "class", oldRml "reference", rr "datatype", rr "constant", rr "graph",
    rr "graphMap", rr "inverseExpression", oldRml "iterator", rr "joinCondition", rr "language",
    oldRml "languageMap", oldRml "logicalSource", rr "object", rr "objectMap", rr "parent",
    rr "parentTriplesMap", rr "predicate", rr "predicateMap", rr "predicateObjectMap",
    oldRml "referenceFormulation", oldRml "version", rr "subject", rr "subjectMap",
    oldRml "source", rr "template", rr "termType" ] ++
  [ rr "defaultGraph", oldRml "JSONPath", rr "SQL2008", rr "IRI", rr "BlankNode", rr "Literal",
    oldRml "XPath", ql "JSONPath", ql "XPath", ql "CSV" ]

/-- The RML-Core / RML-IO counterpart of an original term: the same local name in the new `rml:`
    namespace, except for the terms without counterpart (`rml:BaseSource`, `rr:inverseExpression`,
    `rml:version`, `rr:SQL2008`), for which `none` is returned. -/
def toNew (s : String) : Option String :=
  if s = oldRml "BaseSource" || s = rr "inverseExpression" || s = oldRml "version" || s = rr "SQL2008" then none
  else if strStartsWith s "http://semweb.mmlab.be/ns/rml#" then some (rml (String.ofList (s.toList.drop 30)))
  else if strStartsWith s "http://semweb.mmlab.be/ns/ql#" then some (rml (String.ofList (s.toList.drop 29)))
  else if strStartsWith s "http://www.w3.org/ns/r2rml#" then some (rml (String.ofList (s.toList.drop 27)))
  else none

/-- Original terms whose counterpart is in the current RML vocabulary, and those without one.
    The original's class `rml:referenceFormulation` (lower-case, §10.1) maps to the property. -/
theorem original_vocabulary_mapping :
    (originalVocabulary.filter fun s => match toNew s with | some n => !isRmlVocab n | none => false) = [] ∧
    (originalVocabulary.filter fun s => (toNew s).isNone) =
      [oldRml "BaseSource", rr "inverseExpression", oldRml "version", rr "SQL2008"] := by
  decide

/-- Migrate an original mapping graph: rename vocabulary IRIs; an `rml:source` whose value is a
    literal (original §4.1 "rml:source ... locator") becomes an `rml:FilePath` source with that
    path (migration choice). -/
def migrate (g : Graph) : Graph :=
  let ren : Term → Term := fun
    | .iri s => match toNew s with | some n => .iri n | none => .iri s
    | t => t
  (g.zipIdx.map fun (t, i) =>
    if t.p = .iri (oldRml "source") && t.o.isLiteral then
      let b := Term.bnode ("src" ++ toString i)
      [⟨ren t.s, .iri (rml "source"), b⟩, ⟨b, .iri rdfType, .iri (rml "FilePath")⟩,
       ⟨b, .iri (rml "path"), t.o⟩]
    else [⟨ren t.s, ren t.p, ren t.o⟩]).flatten

def transit (l : String) : String := "http://vocab.org/transit/terms/" ++ l
def wgs (l : String) : String := "http://www.w3.org/2003/01/geo/wgs84_pos#" ++ l

/-- Original §3.1 "Mapping a CSV data source", as triples. -/
def airportGraph : Graph :=
  let am := Term.iri "http://example.com/ns#AirportMapping"
  let tr (s : Term) (p : String) (o : Term) : Triple := ⟨s, .iri p, o⟩
  [ tr am rdfType (.iri (rr "TriplesMap")),
    tr am (oldRml "logicalSource") (.bnode "ls"), tr (.bnode "ls") (oldRml "source") (S "Airport.csv"),
    tr (.bnode "ls") (oldRml "referenceFormulation") (.iri (ql "CSV")),
    tr am (rr "subjectMap") (.bnode "sm"), tr (.bnode "sm") (rr "template") (S "http://airport.example.com/{id}"),
    tr (.bnode "sm") (rr "class") (.iri (transit "Stop")),
    tr am (rr "predicateObjectMap") (.bnode "p1"), tr (.bnode "p1") (rr "predicate") (.iri (transit "route")),
    tr (.bnode "p1") (rr "objectMap") (.bnode "o1"), tr (.bnode "o1") (oldRml "reference") (S "stop"),
    tr (.bnode "o1") (rr "datatype") (.iri (xsd "int")),
    tr am (rr "predicateObjectMap") (.bnode "p2"), tr (.bnode "p2") (rr "predicate") (.iri (wgs "lat")),
    tr (.bnode "p2") (rr "objectMap") (.bnode "o2"), tr (.bnode "o2") (oldRml "reference") (S "latitude"),
    tr am (rr "predicateObjectMap") (.bnode "p3"), tr (.bnode "p3") (rr "predicate") (.iri (wgs "long")),
    tr (.bnode "p3") (rr "objectMap") (.bnode "o3"), tr (.bnode "o3") (oldRml "reference") (S "longitude") ]

/-- After migration, the original §3.1 example produces its printed output:
    `<http://airport.example.com/6523> rdf:type transit:Stop.`, `transit:route "25"^^xsd:int.`,
    `wgs84_pos:lat "50.901389".`, `wgs84_pos:long "4.484444".`; the migrated graph uses only
    defined RML IRIs. -/
theorem original_3_1_migrated :
    let env := mkEnv [("Airport.csv", [[("id", [.str "6523"]), ("stop", [.str "25"]),
                                        ("latitude", [.str "50.901389"]), ("longitude", [.str "4.484444"])]])]
    let s := I "http://airport.example.com/6523"
    sameTriples (outputDataset env (readMapping (migrate airportGraph)) {}).dflt
      [ T s (I rdfType) (I (transit "Stop")), T s (I (transit "route")) (.lit "25" (xsd "int") none),
        T s (I (wgs "lat")) (S "50.901389"), T s (I (wgs "long")) (S "4.484444") ] = true ∧
    undefinedRmlIRIs (migrate airportGraph) = [] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Rml.Original
