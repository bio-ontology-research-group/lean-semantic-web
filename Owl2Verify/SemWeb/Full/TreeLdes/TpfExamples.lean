import Owl2Verify.SemWeb.Full.TreeLdes.Tpf
/-!
  Owl2Verify.SemWeb.Full.TreeLdes.TpfExamples

  The Triple Pattern Fragments document's examples: the Hydra control snippet (its fragment IRI
  is regenerated from the control), the parameter encodings, the HTTP IRI templates, and a
  reference fragment of the introduction's triple that meets every MUST of the document type.
-/

namespace Owl2Verify.SemWeb.Full.TreeLdes.TpfExamples
open Owl2Verify.SemWeb.Full.TreeLdes
open Owl2Verify.SemWeb.Full.TreeLdes.Search
open Owl2Verify.SemWeb.Full.TreeLdes.Tpf

/-- Upper-case hexadecimal digit. -/
def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- Percent-encoding of RFC 3986 for ASCII: unreserved characters (letters, digits, `-._~`) are
kept, others become `%XX`.  (Non-ASCII would need UTF-8 encoding first; not needed here.) -/
def pctEnc (s : String) : String :=
  String.join (s.toList.map fun c =>
    if c.isAlphanum || c = '-' || c = '.' || c = '_' || c = '~' then String.singleton c
    else String.ofList ['%', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)])

/-! ## The Hydra control snippet -/

def dsIri : String := "http://example.org/example#dataset"
def fragIri : String := "http://example.org/example?s=http%3A%2F%2Fexample.org%2Ftopic"
def tmpl : String := "http://example.org/example{?s,p,o}"

def snippet : List Triple :=
  [ (.iri dsIri, voidT "subset", .iri fragIri),
    (.iri dsIri, hydra "search", .bnode "f"),
    (.bnode "f", hydra "template", strLit tmpl),
    (.bnode "f", hydra "mapping", .bnode "a"),
    (.bnode "f", hydra "mapping", .bnode "b"),
    (.bnode "f", hydra "mapping", .bnode "c"),
    (.bnode "a", hydra "variable", strLit "s"), (.bnode "a", hydra "property", rdf "subject"),
    (.bnode "b", hydra "variable", strLit "p"), (.bnode "b", hydra "property", rdf "predicate"),
    (.bnode "c", hydra "variable", strLit "o"), (.bnode "c", hydra "property", rdf "object") ]

def topicSel : Selector := ⟨.const (.iri "http://example.org/topic"), .var "p", .var "o"⟩

/-- The control is read from the snippet, and applied to the selector with subject
`http://example.org/topic` it produces exactly the fragment IRI the document gives. -/
theorem snippet_control :
    readControl snippet dsIri = some ⟨tmpl, "s", "p", "o"⟩ ∧
    controlIri pctEnc ⟨tmpl, "s", "p", "o"⟩ topicSel = fragIri := by
  decide +kernel

/-- "the fragment MUST explicitly be listed as a subset of the dataset". -/
theorem snippet_subset : (Term.iri dsIri, voidT "subset", Term.iri fragIri) ∈ snippet := by
  decide +kernel

/-! ## Parameter encodings -/

theorem encodings :
    encodeParam (.const (.iri "http://example.org/bar")) = "http://example.org/bar" ∧
    encodeParam (.const (strLit "my text")) = "\"my text\"" ∧
    encodeParam (.const (.lit "my text" (rdfNs ++ "langString") (some "en-GB"))) = "\"my text\"@en-gb" ∧
    encodeParam (.const (intLit 42)) = "\"42\"^^http://www.w3.org/2001/XMLSchema#integer" ∧
    encodeParam (.var "var") = "?var" ∧ encodeParam (.var "") = "" := by
  decide +kernel

theorem decodings :
    decodeParam "http://example.org/bar" = some (.const (.iri "http://example.org/bar")) ∧
    decodeParam "\"my text\"" = some (.const (strLit "my text")) ∧
    decodeParam "\"my text\"@en-gb" =
      some (.const (.lit "my text" (rdfNs ++ "langString") (some "en-gb"))) ∧
    decodeParam "\"42\"^^http://www.w3.org/2001/XMLSchema#integer" = some (.const (intLit 42)) ∧
    decodeParam "?var" = some (.var "var") ∧ decodeParam "" = some (.var "") ∧
    decodeParam "?" = none := by
  decide +kernel

/-- Decoding splits at the last double quote, so a text containing `"@` still round-trips
(IRIs and language tags contain no double quote). -/
theorem encoding_roundtrip_quote :
    decodeParam (encodeParam (.const (strLit "a\"@b"))) = some (.const (strLit "a\"@b")) ∧
    decodeParam (encodeParam (.const (.lit "x\"^^y" (rdfNs ++ "langString") (some "en")))) =
      some (.const (.lit "x\"^^y" (rdfNs ++ "langString") (some "en"))) := by
  decide +kernel

/-! ## Selectors -/

theorem selector_wf :
    topicSel.wf = true ∧
    (Selector.mk (.const (.bnode "x")) (.var "p") (.var "o")).wf = false ∧
    (Selector.mk (.var "s") (.const (strLit "p")) (.var "o")).wf = false ∧
    (Selector.mk (.var "s") (.var "p") (.const (strLit "o"))).wf = true := by
  decide +kernel

/-! ## HTTP-based implementation: the example templates -/

theorem http_templates :
    expand pctEnc [("subject", "a"), ("predicate", "b"), ("object", "c")]
      "http://example.org/dataset?subject={subject}&predicate={predicate}&object={object}" =
      "http://example.org/dataset?subject=a&predicate=b&object=c" ∧
    expand pctEnc [("subject", "a"), ("predicate", "b"), ("object", "c")]
      "http://example.org/mydata/fragments/{subject}/{predicate}/{object}/" =
      "http://example.org/mydata/fragments/a/b/c/" := by
  decide +kernel

/-! ## A reference fragment for the introduction's triple -/

def edison : Term := .iri "http://dbpedia.org/resource/Thomas_Edison"
def tesla : Term := .iri "http://dbpedia.org/resource/Nikola_Tesla"
def knows : Term := .iri "http://xmlns.com/foaf/0.1/knows"

def D0 : List Triple :=
  [(edison, knows, tesla), (tesla, knows, edison), (edison, rdfType, .iri "http://example.org/Person")]

def knowsSel : Selector := ⟨.var "s", .const knows, .var "o"⟩
def ctl0 : Control := ⟨tmpl, "s", "p", "o"⟩
def f0 : Fragment := refFragment pctEnc D0 dsIri tmpl knowsSel

theorem f0_values :
    f0.data = [(edison, knows, tesla), (tesla, knows, edison)] ∧ estimate f0 = some 2 ∧
    f0.empty = false := by
  decide +kernel

/-- The data of the reference fragment is in the order that puts the first triple before the
second. -/
theorem f0_ordered :
    DataConsistentOrder (fun a b => a = (edison, knows, tesla) ∧ b = (tesla, knows, edison)) f0 := by
  unfold DataConsistentOrder
  rw [f0_values.1]
  simp

/-- The reference fragment meets every MUST of the document type (Definition, Data, Metadata,
Hypermedia controls), for the IRI assignment of its own control. -/
theorem f0_isTPF : IsTPF D0 pctEnc (controlIri pctEnc ctl0) f0 := by
  have hread : readControl f0.controls dsIri = some ctl0 := by decide +kernel
  refine ⟨by decide +kernel, refFragment_data _ _ _ _ _, ?_, ?_, ?_, ?_⟩
  · exact refFragment_noBnodes _ _ _ _ _ (by decide +kernel)
  · exact refFragment_estimate _ _ _ _ _ (by decide +kernel)
  · exact ⟨by show (readControl f0.controls dsIri).isSome = true; rw [hread]; rfl, by decide +kernel⟩
  · exact refFragment_control _ _ _ _ _ hread

/-- An empty fragment: estimate zero. -/
def fEmpty : Fragment := refFragment pctEnc D0 dsIri tmpl ⟨.var "s", .const (.iri "http://example.org/none"), .var "o"⟩

theorem fEmpty_zero : fEmpty.empty = true ∧ estimate fEmpty = some 0 := by decide +kernel

/-! ## Paging and serialization -/

theorem chunk_example : chunk 2 [1, 2, 3, 4, 5] = [[1, 2], [3, 4], [5]] := by decide

theorem serialization_examples :
    SerializationOk ⟨true, [none, none], [some (.iri "g")], [some (.iri "g")]⟩ ∧
    ¬ SerializationOk ⟨true, [some (.iri "g")], [some (.iri "g")], [some (.iri "g")]⟩ ∧
    SerializationOk ⟨false, [none], [none], [none]⟩ := by
  unfold SerializationOk; decide +kernel

end Owl2Verify.SemWeb.Full.TreeLdes.TpfExamples
