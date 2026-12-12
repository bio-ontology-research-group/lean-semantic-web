import Owl2Verify.SemWeb.Full.Grddl.Agent
/-!
  Owl2Verify.SemWeb.Full.Grddl.TestKit

  Stand-ins for the PARAMETERS, used only by the example and test-case checks. None of these
  is a translation of the specification it stands in for:

  * `simpleResolve`: enough of RFC 3986 5.2 for the references in the checks (absolute IRIs,
    same-document `""` and `#frag`, absolute paths, plain relative paths without `.` / `..`
    segments).
  * `toyRdfParse`: enough of RDF/XML for the documents in the checks (`rdf:RDF` with node
    elements, `rdf:about`, typed node elements, property attributes, property elements with
    `rdf:resource`, a nested node element, or text; `xml:base`). No `rdf:nodeID`, `rdf:ID`,
    `parseType`, `xml:lang`, collections or reification.
  * `xsltOf`: an XSLT processor that knows a fixed set of stylesheets, each identified by an
    `id` attribute on its root element; each stylesheet's behaviour is hand-translated from its
    source (saved under `semweb-audit-scratch/full/grddl/src/tests/`).
  * XML construction helpers.
-/

namespace Owl2Verify.SemWeb.Full.Grddl.TestKit

open Owl2Verify.SemWeb.Full.Grddl

/-! ## IRI resolution stand-in -/

/-- Has a scheme: a non-empty run of characters other than `: / ? #` followed by `:`. -/
def hasScheme (s : List Char) : Bool :=
  match s.span (fun c => c != ':' && c != '/' && c != '?' && c != '#') with
  | (pre, ':' :: _) => !pre.isEmpty
  | _ => false

/-- Drop the fragment. -/
def stripFrag (s : List Char) : List Char := s.takeWhile (· != '#')

/-- Drop query and fragment. -/
def stripQuery (s : List Char) : List Char := s.takeWhile (fun c => c != '#' && c != '?')

/-- Everything up to and including the last `/` of the path. -/
def dirOf (s : List Char) : List Char := ((stripQuery s).reverse.dropWhile (· != '/')).reverse

/-- `scheme://authority` of an IRI with an authority. -/
def authorityOf (s : List Char) : List Char :=
  let (sch, rest) := s.span (· != ':')
  match rest with
  | ':' :: '/' :: '/' :: r => sch ++ [':', '/', '/'] ++ r.takeWhile (fun c => c != '/' && c != '?' && c != '#')
  | _ => sch ++ [':']

/-- Stand-in for RFC 3986 5.2 (see the module comment for its limits). -/
def simpleResolveL (base ref : List Char) : List Char :=
  if hasScheme ref then ref
  else match ref with
    | [] => stripFrag base
    | '#' :: _ => stripFrag base ++ ref
    | '?' :: _ => stripQuery base ++ ref
    | '/' :: '/' :: _ => (base.takeWhile (· != ':')) ++ [':'] ++ ref
    | '/' :: _ => authorityOf base ++ ref
    | _ => dirOf base ++ ref

/-- The resolver used by the checks. -/
def simpleR : Resolver := ⟨fun b r => String.ofList (simpleResolveL b.toList r.toList)⟩

/-! ## XML construction helpers -/

/-- An attribute without namespace. -/
def a (l v : String) : Attr := ⟨⟨"", l⟩, v⟩

/-- A namespaced attribute. -/
def an (ns l v : String) : Attr := ⟨⟨ns, l⟩, v⟩

/-- `grddl:transformation="..."` / `data-view:transformation="..."`. -/
def gtx (v : String) : Attr := an dataViewNs "transformation" v

/-- An XHTML element. -/
def xh (l : String) (as : List Attr) (cs : List Node) : Node := .elem ⟨xhtmlNs, l⟩ as cs

/-- An RDF-namespace element. -/
def rdfE (l : String) (as : List Attr) (cs : List Node) : Node := .elem ⟨rdfNs, l⟩ as cs

/-- `rdf:about`. -/
def about (v : String) : Attr := an rdfNs "about" v

/-- `rdf:resource`. -/
def resource (v : String) : Attr := an rdfNs "resource" v

/-- A text node. -/
def txt (s : String) : Node := .text s

/-- A document retrieved from the given URIs (redirect chain). -/
def mkDoc (q : QName) (as : List Attr) (cs : List Node) (retrieved : List IRI) : Doc :=
  { name := q, attrs := as, children := cs, entity := { retrieval := retrieved } }

/-- An XSLT stylesheet document, identified for `xsltOf` by its `id`. -/
def xslDoc (id : String) : Doc :=
  { name := ⟨"http://www.w3.org/1999/XSL/Transform", "stylesheet"⟩, attrs := [a "id" id],
    children := [] }

/-- An `rdf:RDF` result document. -/
def rdfDoc (cs : List Node) : Doc := { name := ⟨rdfNs, "RDF"⟩, attrs := [], children := cs }

/-! ## RDF/XML stand-in -/

/-- `rdf:type`. -/
def rdfType : IRI := rdfNs ++ "type"

/-- Property attributes: every attribute that is not in the RDF or XML namespace. -/
def propAttrs (subj : Term) (as : List Attr) : Graph :=
  as.filterMap fun at_ =>
    if at_.name.ns == rdfNs || at_.name.ns == xmlNs || at_.name.ns == "" then none
    else some ⟨subj, .iri (at_.name.ns ++ at_.name.lname), .plain at_.value ""⟩

/-- `rdf:value`-style property attributes in the RDF namespace (other than syntax terms). -/
def rdfPropAttrs (subj : Term) (as : List Attr) : Graph :=
  as.filterMap fun at_ =>
    if at_.name.ns == rdfNs && !(["about", "resource", "nodeID", "ID", "parseType", "datatype"].contains at_.name.lname)
    then some ⟨subj, .iri (rdfNs ++ at_.name.lname), .plain at_.value ""⟩ else none

/-- Subject, next free blank node and base IRI of a node element. -/
def nodeHead (r : Resolver) (base : IRI) (k : Nat) (as : List Attr) : Term × Nat × IRI :=
  let b := xmlBaseStep r base as
  match attrValue as ⟨rdfNs, "about"⟩ with
  | some v => (.iri (r.resolve b v), k, b)
  | none => (.bnode k, k + 1, b)

/-- Type triple and attribute triples of a node element. -/
def nodeOwn (q : QName) (as : List Attr) (subj : Term) : Graph :=
  (if q == ⟨rdfNs, "Description"⟩ then [] else [⟨subj, .iri rdfType, .iri (q.ns ++ q.lname)⟩]) ++
  rdfPropAttrs subj as ++ propAttrs subj as

mutual
/-- Property elements of a node: triples and the next free blank node number. -/
def propElts (r : Resolver) (base : IRI) (subj : Term) (k : Nat) : List Node → Graph × Nat
  | [] => ([], k)
  | .text _ :: rest => propElts r base subj k rest
  | .elem q as cs :: rest =>
    let b := xmlBaseStep r base as
    let pred := Term.iri (q.ns ++ q.lname)
    let first : Graph × Nat := match attrValue as ⟨rdfNs, "resource"⟩ with
      | some v => ([⟨subj, pred, .iri (r.resolve b v)⟩], k)
      | none =>
        match nodeEltList r b k cs with
        | some (o, g, k') => (⟨subj, pred, o⟩ :: g, k')
        | none => ([⟨subj, pred, .plain (textOf cs) ""⟩], k)
    let more := propElts r base subj first.2 rest
    (first.1 ++ more.1, more.2)
/-- The first node element among the children: its subject, triples, next blank node. -/
def nodeEltList (r : Resolver) (base : IRI) (k : Nat) : List Node → Option (Term × Graph × Nat)
  | [] => none
  | .text _ :: rest => nodeEltList r base k rest
  | .elem q as cs :: _ =>
    let h := nodeHead r base k as
    let pe := propElts r h.2.2 h.1 h.2.1 cs
    some (h.1, nodeOwn q as h.1 ++ pe.1, pe.2)
end

/-- A node element: its subject, triples and the next free blank node number. -/
def nodeElt (r : Resolver) (base : IRI) (k : Nat) : Node → Option (Term × Graph × Nat)
  | .text _ => none
  | .elem q as cs =>
    let h := nodeHead r base k as
    let pe := propElts r h.2.2 h.1 h.2.1 cs
    some (h.1, nodeOwn q as h.1 ++ pe.1, pe.2)

/-- All node elements of `rdf:RDF`. -/
def nodeElts (r : Resolver) (base : IRI) : Nat → List Node → Graph
  | _, [] => []
  | k, n :: ns =>
    match nodeElt r base k n with
    | some (_, g, k') => g ++ nodeElts r base k' ns
    | none => nodeElts r base k ns

/-- Stand-in for the RDF/XML parser: defined on documents with an `rdf:RDF` root. -/
def toyRdfParse (r : Resolver) (d : Doc) (base : IRI) : Option Graph :=
  if d.HasRdfRoot then some (nodeElts r (xmlBaseStep r base d.attrs) 0 d.children) else none

/-! ## Stylesheet stand-ins (hand-translated from the saved sources) -/

/-- `embeddedRDF.xsl` (GRDDL library): copies the embedded `rdf:RDF` blocks of the source. -/
def embeddedRdf (r : Resolver) (src : Doc) : Doc :=
  rdfDoc ((src.elements r).flatMap fun e => if e.name == ⟨rdfNs, "RDF"⟩ then e.children else [])

/-- `simpleTransform.xsl`: `<rdf:Description rdf:about=""><dc:title><xsl:value-of
select="/html:html/html:head/html:title"/></dc:title>`. -/
def simpleTransform (src : Doc) : Doc :=
  let titles := (childElems src.children).filter (fun (q, _, _) => isXhtml q "head") |>.flatMap
    fun (_, _, cs) => (childElems cs).filter (fun (q, _, _) => isXhtml q "title")
  let t := match titles.head? with | some (_, _, cs) => textOf cs | none => ""
  rdfDoc [rdfE "Description" [about ""] [.elem ⟨"http://purl.org/dc/elements/1.1/", "title"⟩ [] [txt t]]]

/-- `foaf2con.xsl`: each `foaf:Agent` becomes `<con:SocialEntity rdf:about="{@rdf:about}"/>`. -/
def foaf2con (r : Resolver) (src : Doc) : Doc :=
  rdfDoc ((src.elements r).filterMap fun e =>
    if e.name == ⟨"http://xmlns.com/foaf/0.1/", "Agent"⟩ then
      some (.elem ⟨"http://www.w3.org/2000/10/swap/pim/contact#", "SocialEntity"⟩
        [about ((attrValue e.attrs ⟨rdfNs, "about"⟩).getD "")] [])
    else none)

/-- `glean-profile` (GRDDL library), reduced to what the checks need: each `a` / `link` with
`rel` containing `profileTransformation` gives `<> grddl:profileTransformation <href>`. -/
def gleanProfile (r : Resolver) (src : Doc) : Doc :=
  rdfDoc [rdfE "Description" [about ""]
    ((relHrefs r src "profileTransformation").map fun h =>
      .elem ⟨dataViewNs, "profileTransformation"⟩ [resource h] [])]

/-- An XSLT processor for a fixed table of stylesheets: `fixed` gives constant outputs (for
stylesheets with a single `match="/"` template producing literal output), `computed` gives
the input-dependent ones. Unknown stylesheets fail. -/
def xsltOf (fixed : List (String × Doc)) (computed : String → Doc → Option Doc) :
    Doc → Doc → Option Doc :=
  fun tx src =>
    match attrValue tx.attrs ⟨"", "id"⟩ with
    | some id =>
      match fixed.find? (·.1 == id) with
      | some (_, d) => some d
      | none => computed id src
    | none => none

/-- A representation served as `application/xml`. -/
def xmlRep (d : Doc) : Rep := ⟨"application/xml", d⟩

/-- A representation served as `application/rdf+xml`. -/
def rdfRep (d : Doc) : Rep := ⟨"application/rdf+xml", d⟩

/-- A lookup table as the dereferencing function. -/
def table (t : List (IRI × List Rep)) : IRI → List Rep :=
  fun i => match t.find? (·.1 == i) with | some (_, rs) => rs | none => []

end Owl2Verify.SemWeb.Full.Grddl.TestKit
