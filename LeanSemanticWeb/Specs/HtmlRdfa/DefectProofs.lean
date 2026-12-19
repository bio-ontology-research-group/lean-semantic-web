import LeanSemanticWeb.Specs.HtmlRdfa.ChecksHtml
import LeanSemanticWeb.Specs.HtmlRdfa.ChecksLite
import LeanSemanticWeb.Specs.HtmlRdfa.ChecksMicrodata

/-!
# HTML+RDFa, RDFa Lite, XHTML+RDFa, Microdata to RDF: defect statements (batch d8)

Entries HTML-RDFA-O1, O4, O11, O19, O21, O23. Where a theorem rests on a reading that is a helper
defined here (not the module's transcription), the doc comment says so.
-/

namespace LeanSemanticWeb.Specs.HtmlRdfa.DefectProofs

open LeanSemanticWeb.Specs.HtmlRdfa
open LeanSemanticWeb.Specs.HtmlRdfa.ChecksHtml (el bn ir lit schema run docIRI P)

/-! ## O1: HTML+RDFa 3.1 item 11, "immediately after sub-step 2" -/

/-- The datatype branch of RDFa Core 7.5 step 11 with the order of HTML+RDFa 3.1 item 11 read
literally: sub-step 1 (a typed literal "if @datatype is present and is not XMLLiteral and
has a non-empty value"), sub-step 2 (empty datatype: plain literal), then item 11 (HTML), then
sub-step 3 (XMLLiteral). Helper defined here; `htmlLiteral` and `serialize` are the module's
`Rules.htmlLiteral` and `Rules.serializeHtml`; `d` is the evaluated datatype IRI. -/
def datatypeBranchLiteralOrder (htmlLiteral : Bool) (serialize : List Node → Str)
    (lex : Str) (cs : List Node) (xml : Option Str) (d : IRI) : Option Term :=
  if d != rdfXMLLiteral then some (.lit (.typed lex d))                       -- sub-step 1
  else if htmlLiteral && d == rdfHTML then some (.lit (.typed (serialize cs) rdfHTML))  -- item 11
  else xml.map fun s => .lit (.typed s rdfXMLLiteral)                         -- sub-step 3

/-- HTML-RDFA-O1, HTML+RDFa 3.1 item 11 against RDFa Core 7.5 step 11: with item 11 placed
"immediately after sub-step 2", sub-step 1 has already produced a typed literal for `rdf:HTML`, so
the HTML rule never applies, whatever the switch and the serialiser (first conjunct, over the helper
`datatypeBranchLiteralOrder`); the module's processor, which tests `rdf:HTML` first, gives the
serialised children `a&lt;<b>x</b><br>` (second conjunct, module's `processHtml`), whereas the
literal order would give the text value `a<x` (third conjunct). -/
theorem html_rdfa_o1_item11_never_applies :
    (∀ hl ser lex cs xml, datatypeBranchLiteralOrder hl ser lex cs xml rdfHTML =
      some (.lit (.typed lex rdfHTML))) ∧
    run (el (hs% "html") [] [el (hs% "body") [] [el (hs% "div")
      [hat% "property" "http://e/p", hat% "datatype" "rdf:HTML"]
      [htx% "a<", el (hs% "b") [] [htx% "x"], el (hs% "br") [] []]]]) =
      [⟨ir docIRI, hs% "http://e/p", .lit (.typed (hs% "a&lt;<b>x</b><br>") rdfHTML)⟩] ∧
    datatypeBranchLiteralOrder true serHtmlList
      (Node.textContentList [htx% "a<", el (hs% "b") [] [htx% "x"], el (hs% "br") [] []])
      [htx% "a<", el (hs% "b") [] [htx% "x"], el (hs% "br") [] []] none rdfHTML =
      some (.lit (.typed (hs% "a<x") rdfHTML)) := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro hl ser lex cs xml
  have : (rdfHTML != rdfXMLLiteral) = true := by decide +kernel
  simp [datatypeBranchLiteralOrder, this]

/-! ## O4: HTML+RDFa 3.4, "All active namespaces ... MUST be placed in each top-level element" -/

/-- The declarations put on a top-level element of an XML literal when the sentence of 3.4 is read
literally: every active namespace (the default namespace and every IRI mapping in scope), except
those the element declares itself. Helper defined here, parallel to the module's `injectedDecls`
(which adds only the namespaces the subtree uses). -/
def injectedDeclsAllActive (mappings : Mappings) (defaultNs : Option IRI) (n : Node) : Option Attrs :=
  match n with
  | .text _ => some []
  | .element _ as _ =>
    let own := (as.filter (fun kv => isNsDeclName kv.1)).map (fun kv => declaredPrefix kv.1)
    some ((match defaultNs with
            | some ns => if own.contains [] then [] else [(hs% "xmlns", ns)]
            | none => []) ++
      mappings.filterMap (fun (p, ns) => if own.contains p then none else some (hs% "xmlns:" ++ p, ns)))

/-- The XML literal of the child nodes under the literal reading (helper, parallel to the module's
`xmlLiteralStandIn`). -/
def xmlLiteralAllActive (mappings : Mappings) (defaultNs : Option IRI) (cs : List Node) : Option Str :=
  cs.foldl (fun acc n =>
    match acc, injectedDeclsAllActive mappings defaultNs n with
    | some s, some ds => some (s ++ serXmlNode ds n)
    | _, _ => none) (some [])

/-- The two `rect` children of the `svg` element of HTML+RDFa Example 3. -/
def ex3Rects : List Node :=
  [el (hs% "rect") [hat% "width" "300", hat% "height" "100", hat% "style" "fill:rgb(0,0,255);stroke-width:1; stroke:rgb(0,0,0)"] [],
   el (hs% "rect") [hat% "width" "50", hat% "height" "50", hat% "style" "fill:rgb(255,0,0);stroke-width:2;stroke:rgb(0,0,0)"] []]

/-- The IRI mappings declared by `xmlns:ex` and `xmlns:rdf` on the `p` of Example 3. -/
def ex3Mappings : Mappings :=
  [(hs% "ex", hs% "http://example.org/vocab#"), (hs% "rdf", hs% "http://www.w3.org/1999/02/22-rdf-syntax-ns#")]

/-- `p` occurs in `s` (helper). -/
def isInfix (p s : Str) : Bool := (List.range (s.length + 1)).any fun i => p.isPrefixOf (s.drop i)

/-- HTML-RDFA-O4, HTML+RDFa 3.4 against Examples 3-4: Example 4 prints the XML literal of Example 3
without `xmlns:ex` and `xmlns:rdf` ("they are not preserved"), which is what the module's
`xmlLiteralStandIn` produces (first conjunct); read literally, the sentence "All active namespaces
... MUST be placed in each top-level element" (helper `xmlLiteralAllActive`) puts both
declarations on each `rect` (second conjunct), so the literal differs from the printed one (third). -/
theorem html_rdfa_o4_active_namespaces :
    let svgNs := hs% "http://www.w3.org/2000/svg"
    let printed := hs% "<rect xmlns=\"http://www.w3.org/2000/svg\" width=\"300\" height=\"100\" style=\"fill:rgb(0,0,255);stroke-width:1; stroke:rgb(0,0,0)\"/><rect xmlns=\"http://www.w3.org/2000/svg\" width=\"50\" height=\"50\" style=\"fill:rgb(255,0,0);stroke-width:2;stroke:rgb(0,0,0)\"/>"
    xmlLiteralStandIn ex3Mappings (some svgNs) ex3Rects = some printed ∧
    (match xmlLiteralAllActive ex3Mappings (some svgNs) ex3Rects with
      | some s => isInfix (hs% " xmlns:ex=\"http://example.org/vocab#\"") s &&
                  isInfix (hs% " xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"") s
      | none => false) = true ∧
    xmlLiteralAllActive ex3Mappings (some svgNs) ex3Rects ≠ some printed := by
  decide +kernel

/-! ## O11: @datetime together with @datatype rdf:XMLLiteral -/

/-- Reading B of HTML+RDFa 3.1 item 9 ("The literal value is the value contained in the @datetime
attribute") for `rdf:XMLLiteral` and `rdf:HTML`: the element is processed as if its children were
the text of its `@datetime`. Helper defined here; reading A is the module's processor, which
serialises the children. -/
def datetimeAsContent : Node → Node
  | .element n as cs =>
    match as.lookup (hs% "datetime") with
    | some d => .element n as [.text d]
    | none => .element n as cs
  | t => t

/-- HTML-RDFA-O11: for `<time property="http://e/p" datatype="rdf:XMLLiteral" datetime="2013-03-03">
March 2013</time>` the text of item 9 allows two readings: the module's processor (reading A) gives
the XML literal of the children, `March 2013`; the processor applied to the element with its
`@datetime` as content (reading B, helper `datetimeAsContent`) gives `2013-03-03`. Different
literals. -/
theorem html_rdfa_o11_datetime_with_xmlliteral :
    let t := el (hs% "time") [hat% "property" "http://e/p", hat% "datatype" "rdf:XMLLiteral",
      hat% "datetime" "2013-03-03"] [htx% "March 2013"]
    let doc (x : Node) := el (hs% "html") [] [el (hs% "body") [] [x]]
    run (doc t) = [⟨ir docIRI, hs% "http://e/p", .lit (.typed (hs% "March 2013") rdfXMLLiteral)⟩] ∧
    run (doc (datetimeAsContent t)) =
      [⟨ir docIRI, hs% "http://e/p", .lit (.typed (hs% "2013-03-03") rdfXMLLiteral)⟩] ∧
    run (doc t) ≠ run (doc (datetimeAsContent t)) := by
  decide +kernel

/-! ## O19: Microdata to RDF 4 against 6.3 step 9.6 -/

/-- HTML-RDFA-O19, Microdata 4 against 6.3 step 9.6 and Example 9: the sentence of 4 ("generate
triples associating the source property IRI with the target property IRI using ... subPropertyOf
...") gives, for the default registry, the schema-level triple `schema:additionalType
rdfs:subPropertyOf rdf:type` (module's `Registry.relationTriples`); the algorithm of 6.3 on Example 7
produces the instance triples of Example 9 and none of the registry's triples. -/
theorem html_rdfa_o19_registry_triples_vs_algorithm :
    Microdata.Registry.relationTriples Microdata.defaultRegistry =
      [⟨.iri (hs% "http://schema.org/additionalType"),
        hs% "http://www.w3.org/2000/01/rdf-schema#subPropertyOf", .res (.iri rdfType)⟩] ∧
    (ChecksMicrodata.md ChecksMicrodata.dflt ChecksMicrodata.docA ChecksMicrodata.mdEx7).iso
      ChecksMicrodata.mdEx9 = true ∧
    (Microdata.Registry.relationTriples Microdata.defaultRegistry).all (fun t =>
      !(ChecksMicrodata.md ChecksMicrodata.dflt ChecksMicrodata.docA ChecksMicrodata.mdEx7).contains t) =
      true := by
  decide +kernel

/-! ## O21: RDFa Lite 3.1, "non-RDFa usage patterns" of rel and rev -/

/-- HTML-RDFA-O21, RDFa Lite 3.1: the module has to supply the host's notion of "RDFa usage" of
`@rel` as a parameter (`LiteHost.rdfaUsagePattern`), because the text gives none. With the
module's default reading (a CURIE or IRI token), `<a rel="next" href="http://e/n">` is a non-RDFa
usage and gets no warning (first conjunct), yet the XHTML+RDFa processor reads it as an RDFa
pattern and generates the triple `<doc> xhv:next <http://e/n>` (second); a host that calls every
`@rel` value an RDFa usage (a `LiteHost` with another `rdfaUsagePattern`, helper in the statement)
makes the same element a warning (third). -/
theorem html_rdfa_o21_rel_usage_pattern :
    let a := el (hs% "a") [hat% "rel" "next", hat% "href" "http://e/n"] []
    liteWarnings ChecksLite.htmlHost a = [] ∧
    ChecksLite.xgraph (el (hs% "html") [] [el (hs% "body") [] [a]]) =
      [⟨.iri docIRI, hs% "http://www.w3.org/1999/xhtml/vocab#next", .res (.iri (hs% "http://e/n"))⟩] ∧
    liteWarnings { ChecksLite.htmlHost with rdfaUsagePattern := fun _ => true } a ≠ [] := by
  decide +kernel

/-! ## O23: XHTML+RDFa 5.1, default datatype "string" -/

/-- HTML-RDFA-O23, XHTML+RDFa 5.1 table against RDFa Core step 11: for an element with
`@property`, `lang="en"` and no `@datatype`, the module's processor gives the plain literal
`"x"@en` (RDFa Core step 11); the table's "default value is string" would give
`"x"^^xsd:string` (a literal written out in the statement), which is a different term. -/
theorem html_rdfa_o23_default_datatype :
    let d := el (hs% "html") [] [el (hs% "body") [] [
      el (hs% "span") [hat% "property" "http://e/p", hat% "lang" "en", hat% "xml:lang" "en"] [htx% "x"]]]
    ChecksLite.xgraph d =
      [⟨.iri docIRI, hs% "http://e/p", .lit (.plain (hs% "x") (some (hs% "en")))⟩] ∧
    ChecksLite.xgraph d ≠
      [⟨.iri docIRI, hs% "http://e/p", .lit (.typed (hs% "x") (xsdName (hs% "string")))⟩] := by
  decide +kernel

end LeanSemanticWeb.Specs.HtmlRdfa.DefectProofs
