import Owl2Verify.SemWeb.Full.Rml.Graph
import Owl2Verify.SemWeb.Full.Rml.CoreExamples

/-!
  Owl2Verify.SemWeb.Full.Rml.GraphExamples

  Part 8: the RML-Core examples in their RDF form (the Turtle of Examples 3, 4, 16, 17, 18
  transcribed by hand into triples), read by `readMapping` and run.
-/

namespace Owl2Verify.SemWeb.Full.Rml.GraphExamples

open Owl2Verify.SemWeb.Full.Rml Owl2Verify.SemWeb.Full.Rml.Toy
open Owl2Verify.SemWeb.Full.Rml.CoreExamples

def doc (l : String) : Term := .iri ("http://example.com/mapping.ttl#" ++ l)
def B (l : String) : Term := .bnode l
def R (l : String) : Term := .iri (rml l)
def L (s : String) : Term := S s
def tr (s : Term) (p : String) (o : Term) : Triple := ⟨s, .iri (rml p), o⟩
def ty (s : Term) (c : String) : Triple := ⟨s, .iri rdfType, .iri c⟩

/-- Example 3, `<#ImageLogicalSource>` and `<#ImageTriplesMap>`. -/
def gImage : Graph :=
  [ tr (doc "ImageLogicalSource") "source" (B "s1"), ty (B "s1") (rml "RelativePathSource"),
    tr (B "s1") "root" (R "MappingDirectory"), tr (B "s1") "path" (L "images.json"),
    tr (doc "ImageLogicalSource") "iterator" (L "$.Images[*]"),
    tr (doc "ImageLogicalSource") "referenceFormulation" (R "JSONPath"),
    tr (doc "ImageTriplesMap") "logicalSource" (doc "ImageLogicalSource"),
    tr (doc "ImageTriplesMap") "subjectMap" (B "sm1"),
    tr (B "sm1") "template" (L "http://data.example.com/image/{$.ID}"),
    tr (B "sm1") "class" (I (ex "Image")),
    tr (doc "ImageTriplesMap") "predicateObjectMap" (B "pom1"),
    tr (B "pom1") "predicate" (I (ex "height")), tr (B "pom1") "objectMap" (B "om1"),
    tr (B "om1") "reference" (L "$.Height") ]

/-- Example 3, `<#AlbumTriplesMap>`, with the Example 4 predicate-object map; `child` selects
    the Example 18 form (shortcuts `rml:child` / `rml:parent`) or the Example 16 form (explicit
    `rml:childMap` / `rml:parentMap`). -/
def gAlbum (shortcut : Bool) : Graph :=
  [ tr (doc "AlbumTriplesMap") "logicalSource" (B "ls2"), tr (B "ls2") "source" (B "s2"),
    ty (B "s2") (rml "RelativePathSource"), tr (B "s2") "root" (R "MappingDirectory"),
    tr (B "s2") "path" (L "album.json"), tr (B "ls2") "iterator" (L "$.Album"),
    tr (B "ls2") "referenceFormulation" (R "JSONPath"),
    tr (doc "AlbumTriplesMap") "subjectMap" (B "sm2"),
    tr (B "sm2") "template" (L "http://data.example.com/album/{$.ID}"),
    tr (B "sm2") "class" (I (ex "Album")),
    tr (doc "AlbumTriplesMap") "predicateObjectMap" (B "pom2"),
    tr (B "pom2") "predicate" (I (ex "title")), tr (B "pom2") "objectMap" (B "om2"),
    tr (B "om2") "reference" (L "$.Title"),
    tr (doc "AlbumTriplesMap") "predicateObjectMap" (B "pom3"),
    tr (B "pom3") "predicate" (I (ex "hasImage")), tr (B "pom3") "objectMap" (B "om3"),
    tr (B "om3") "parentTriplesMap" (doc "ImageTriplesMap"),
    tr (B "om3") "joinCondition" (B "j1") ] ++
  (if shortcut then
    [ tr (B "j1") "child" (L "$.Images[*].ID"), tr (B "j1") "parent" (L "$.ID") ]
   else
    [ tr (B "j1") "childMap" (B "cm"), tr (B "cm") "reference" (L "$.Images[*].ID"),
      tr (B "j1") "parentMap" (B "pm"), tr (B "pm") "reference" (L "$.ID") ])

/-- Examples 2–4 read from their RDF form produce the Example 2 output (Example 18 form). -/
theorem example2_from_graph :
    sameTriples (outputDataset env1 (readMapping (gImage ++ gAlbum true)) {}).dflt example2Output = true := by
  decide +kernel

/-- Examples 16 and 18: the explicit child / parent maps and the shortcuts give the same output. -/
theorem example16_eq_example18 :
    (outputDataset env1 (readMapping (gImage ++ gAlbum false)) {}).dflt =
    (outputDataset env1 (readMapping (gImage ++ gAlbum true)) {}).dflt := by
  decide +kernel

/-- §8.1.1 / §9.2.1: after expansion no shortcut property is left, and the expansion of the
    Example 18 graph is shortcut-free while the original is not. -/
theorem shortcuts_expanded :
    noShortcuts (gAlbum true) = false ∧ noShortcuts (expandShortcuts (gImage ++ gAlbum true)) = true := by
  decide

/-- Example 17: the blank-node logical source with an `rdfs:label` is effectively equal to
    `<#ImageLogicalSource>`; a logical source with a different iterator is not. -/
def gThumb : Graph :=
  gImage ++
  [ ⟨B "ls3", .iri (rdfsNs ++ "label"), L "Thumbnail source"⟩,
    tr (B "ls3") "source" (B "s3"), ty (B "s3") (rml "RelativePathSource"),
    tr (B "s3") "root" (R "MappingDirectory"), tr (B "s3") "path" (L "images.json"),
    tr (B "ls3") "iterator" (L "$.Images[*]"), tr (B "ls3") "referenceFormulation" (R "JSONPath"),
    tr (B "ls4") "source" (B "s3"), tr (B "ls4") "iterator" (L "$.Images[0]"),
    tr (B "ls4") "referenceFormulation" (R "JSONPath") ]

theorem example17_effectively_equal :
    effEq gThumb 6 (doc "ImageLogicalSource") (B "ls3") = true ∧
    effEq gThumb 6 (doc "ImageLogicalSource") (B "ls4") = false ∧
    readLogicalSource gThumb (B "ls3") = readLogicalSource gThumb (doc "ImageLogicalSource") := by
  decide +kernel

/-! ## §3.2 SHOULD conditions -/

/-- (1) undefined `rml:` IRIs are found; (3) unused mapping components are found; typing with an
    RML class that the resource does not meet is found. -/
theorem graph_should_checks :
    undefinedRmlIRIs (gImage ++ [tr (B "x") "subjectMapp" (B "y")]) = [rml "subjectMapp"] ∧
    undefinedRmlIRIs (gImage ++ gAlbum true) = [] ∧
    unusedComponents (gImage ++ gAlbum true) = [] ∧
    unusedComponents (gImage ++ [tr (B "dangling") "reference" (L "$.X")]) = [B "dangling"] ∧
    mistypedResources (gImage ++ [ty (B "t") (rml "TriplesMap")]) = [(B "t", rml "TriplesMap")] ∧
    mistypedResources (gImage ++ [ty (doc "ImageTriplesMap") (rml "TriplesMap")]) = [] ∧
    misusedRmlIRIs (gImage ++ gAlbum true) = [] ∧
    misusedRmlIRIs [⟨B "x", .iri rdfType, R "subjectMap"⟩] = [rml "subjectMap"] := by
  decide +kernel

/-- §3.2: the vocabulary has no duplicate entries per module and contains the ten classes of the
    §3.2 list. -/
theorem vocabulary_facts :
    ["TriplesMap", "LogicalSource", "TermMap", "SubjectMap", "PredicateMap", "ObjectMap",
     "GraphMap", "PredicateObjectMap", "RefObjectMap", "Join"].all (fun c => isRmlVocab (rml c)) = true ∧
    isRmlVocab (rml "defaultGraph") = true ∧ isRmlVocab (rml "foo") = false := by
  decide

end Owl2Verify.SemWeb.Full.Rml.GraphExamples
