import LeanSemanticWeb.Specs.SparqlResults.CrossFormat
/-!
  LeanSemanticWeb.Specs.SparqlResults.DefectProofs

  Statements of audit defects NSPF-32 and NSPF-49 (their entries name the module
  SparqlQueryForms, but both are about the SPARQL Query Results formats document, so they live
  here).  NSPF-36 is already stated by `json5_ne_output_srx` and
  `json5_xml_second_solution_differs` in `CrossFormat` and is not restated; NSPF-51 is a
  mislabelled reference with nothing transcribed.
-/

namespace LeanSemanticWeb.Specs.SparqlResults.DefectProofs

open LeanSemanticWeb.Specs.SparqlResults

/-! ## NSPF-32: data.n3 and output.srx (XML 3.1) -/

/-- A triple of the saved file `data.n3` of XML 3.1: subject label, predicate IRI, object. -/
abbrev Tr := String × String × Term

private def foaf (l : String) : String := "http://xmlns.com/foaf/0.1/" ++ l
private def exNs (l : String) : String := "http://ns.example.org/#" ++ l

/-- The file `data.n3` referred to by "example.rq operating on query graph Turtle/N3 data in
data.n3" (XML 3.1), transcribed from the saved file (my transcription; it is not in the
module's earlier files).  Blank node subjects are `a`, `b`. -/
def dataN3 : List Tr :=
  [ ("a", foaf "name", .lit "Alice" .plain),
    ("a", foaf "homepage", .iri "http://work.example.org/alice/"),
    ("a", foaf "mbox", .lit "" .plain),
    ("a", exNs "blurb", .lit "<p xmlns=\"http://www.w3.org/1999/xhtml\">My name is <em>Alice</em></p>"
      (.typed rdfXMLLiteral)),
    ("a", foaf "knows", .bnode "b"),
    ("b", foaf "name", .lit "Bob" (.lang "en")),
    ("b", foaf "mbox", .iri "mailto:bob@work.example.org"),
    ("b", foaf "homepage", .iri "http://work.example.org/bob/"),
    ("b", exNs "ageInYears", .lit "30" (.typed xsdInteger)),
    ("b", foaf "knows", .bnode "a") ]

/-- Objects of a subject for a predicate. -/
def objs (d : List Tr) (s p : String) : List Term :=
  (d.filter fun t => t.1 == s && t.2.1 == p).map fun t => t.2.2

/-- The labels used for the blank nodes in `output.srx`. -/
def outLabel : String → String
  | "a" => "r1"
  | "b" => "r2"
  | l => l

/-- The lexical form of a name, for ORDER BY. -/
def lexOf : Term → String
  | .lit l _ => l
  | _ => ""

/-- The name bound in a solution (lexical form), for ORDER BY ?name. -/
def nameOf (s : Solution) : String := lexOf ((s.find? (·.1 == "name")).map (·.2) |>.getD (.lit "" .plain))

/-- `ORDER BY ?name`: `s` comes no later than `t`. -/
def nameLe (s t : Solution) : Bool := !decide (nameOf t < nameOf s)

/-- Stable insertion (helper; structural recursion so that the kernel can evaluate it). -/
def insertBy (le : Solution → Solution → Bool) (x : Solution) : SolutionSeq → SolutionSeq
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertBy le x ys

/-- Evaluation of `example.rq` (XML 3.1) over a list of triples:
`SELECT ?x ?hpage ?name ?mbox ?age ?blurb ?friend FROM <data.n3> WHERE { ?x foaf:name ?name .
?x foaf:mbox ?mbox . ?x foaf:homepage ?hpage . ?x foaf:knows ?friend .
OPTIONAL { ?x ex:ageInYears ?age } . OPTIONAL { ?x ex:blurb ?blurb } } ORDER BY ?name`.
Only the shape of this data is handled (subjects are blank nodes; `friend` is a blank node);
blank nodes are labelled with `outLabel`.  Helper written for this file. -/
def evalExampleRq (d : List Tr) (subjects : List String) : SolutionSeq :=
  let sols := subjects.flatMap fun s =>
    (objs d s (foaf "name")).flatMap fun n =>
    (objs d s (foaf "mbox")).flatMap fun m =>
    (objs d s (foaf "homepage")).flatMap fun h =>
    (objs d s (foaf "knows")).flatMap fun f =>
      let age := (objs d s (exNs "ageInYears")).map (fun t => [("age", t)])
      let blurb := (objs d s (exNs "blurb")).map (fun t => [("blurb", t)])
      let ageAlts := if age.isEmpty then [[]] else age
      let blurbAlts := if blurb.isEmpty then [[]] else blurb
      ageAlts.flatMap fun ag => blurbAlts.map fun bl =>
        [("x", Term.bnode (outLabel s)), ("hpage", h), ("name", n), ("mbox", m)] ++ ag ++ bl ++
          [("friend", match f with | .bnode l => Term.bnode (outLabel l) | t => t)]
  sols.foldr (insertBy nameLe) []

/-- The solutions as listed in `output.srx`. -/
def outputSols : SolutionSeq :=
  match outputDoc.body with
  | .bindings s => s
  | .boolean _ => []

/-- Two solutions agree on every variable of the header. -/
def agreeOn (vars : List String) (μ ν : Solution) : Bool :=
  vars.all fun v => μ.get v == ν.get v

/-- NSPF-32, XML 3.1: running `example.rq` over the saved `data.n3` (blank nodes labelled as in
the output) gives two solutions; the second agrees with the second solution of `output.srx` on
every variable, the first differs from the first solution of `output.srx` exactly in `blurb`
(`data.n3` has `<em>Alice</em>`, `output.srx` has `<b>alice</b>`).  So the result file is not
the result of the query on the data file.  Uses the helper `evalExampleRq` and my
transcription `dataN3`. -/
theorem nspf_32_data_n3_output_srx_differ :
    (evalExampleRq dataN3 ["a", "b"]).length = 2 ∧
    (match evalExampleRq dataN3 ["a", "b"], outputSols with
     | [e₁, e₂], [o₁, o₂] =>
        agreeOn outputDoc.head.vars e₂ o₂ && !agreeOn outputDoc.head.vars e₁ o₁ &&
        outputDoc.head.vars.filter (fun v => e₁.get v != o₁.get v) == ["blurb"]
     | _, _ => false) = true := by
  decide +kernel

/-! ## NSPF-49: labels in the shared example table (CSV/TSV 1.1, 3.3, 4.3) -/

/-- Renaming of the blank node labels of the CSV example (and table 1.1) to those of the TSV
example. -/
def renameBlank : Term → Term
  | .bnode "b0" => .bnode "blank0"
  | .bnode "b1" => .bnode "blank1"
  | t => t

/-- NSPF-49: the table of 1.1 (labels `b0`, `b1`, as in the CSV example of 3.3) and the rows the
TSV example of 4.3 serializes (labels `blank0`, `blank1`) are different solution sequences, and
they differ only in the blank node labels. -/
theorem nspf_49_labels_differ :
    table11Rows ≠ table43Rows ∧
    table11Rows.map (fun μ => μ.map fun p => (p.1, renameBlank p.2)) = table43Rows := by
  decide +kernel

end LeanSemanticWeb.Specs.SparqlResults.DefectProofs
