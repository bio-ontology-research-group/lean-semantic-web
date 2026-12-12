import Owl2Verify.SemWeb.Full.VoidDqv.VoidData

/-!
  Owl2Verify.SemWeb.Full.VoidDqv.Void
  "Describing Linked Datasets with the VoID Vocabulary", W3C Interest Group Note 03 March 2011
  (https://www.w3.org/TR/void/, saved as src/void.html / src/void.txt), translated section by
  section: the axioms the prose states, the prose constraints as decidable checks over graphs,
  the algorithms (vocabulary URI, uriSpace to regular expression, URI lookup, well-known URI,
  redirect handling, backlink discovery, statistics, partitions), and a semantics of VoID
  descriptions relating `void:Dataset` resources to the sets of triples they stand for.

  The status of the document: an Interest Group Note ("This is a draft document and may be
  updated, replaced or obsoleted"); section 8 says the index tables are not normative and that
  "the normative definition of these terms is the VoID vocabulary document [VOID-VOC]".
-/

namespace Owl2Verify.SemWeb.Full.VoidDqv.Void

open Owl2Verify.SemWeb.Full.VoidDqv

/-! ## 1.2 Document conventions -/

/-- 1.2: the namespace table of the document, as printed (`wv:` is bound to
    `http://vocab.org/waiver/terms/norms`). -/
def docPrefixes : Prefixes :=
  [("void", "http://rdfs.org/ns/void#"), ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
   ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"), ("owl", "http://www.w3.org/2002/07/owl#"),
   ("xsd", "http://www.w3.org/2001/XMLSchema#"), ("dcterms", "http://purl.org/dc/terms/"),
   ("foaf", "http://xmlns.com/foaf/0.1/"), ("wv", "http://vocab.org/waiver/terms/norms"),
   ("sd", "http://www.w3.org/ns/sparql-service-description#")]

/-- 2.4 cites the Waiver vocabulary [WAIVER], `http://vocab.org/waiver/terms/`, whose terms are
    `norms` and `waiver`. -/
def waiverNs : String := "http://vocab.org/waiver/terms/"

/-- Observation: with the printed binding, `wv:norms` (used in the example of 2.4) does not
    expand to the Waiver vocabulary's `norms` property. -/
theorem wv_norms_misbound :
    expand docPrefixes "wv:norms" = "http://vocab.org/waiver/terms/normsnorms" ∧
    expand docPrefixes "wv:norms" ≠ waiverNs ++ "norms" := by
  decide +kernel

/-- The same, read off the example graph of 2.4 as parsed: its predicates are `normsnorms` and
    `normswaiver` of the waiver namespace. -/
theorem ex2_4_predicates :
    voidEx_2_4.map (·.p) = ["rdf:type", "dcterms:license", "wv:normsnorms", "wv:normswaiver"] := by
  decide +kernel

/-! ## Axioms stated in the prose of sections 1-7 -/

/-- Axioms that the body text states in words (each with its section):
    * 1.4 "void:Linkset is a subclass of void:Dataset";
    * 2.6 "The domain of the property [void:feature] is void:Dataset and its range is
      void:TechnicalFeature"; the W3C format URIs "are instances of class
      http://www.w3.org/ns/formats/vocab-data/Format, which is a sub-class of
      void:TechnicalFeature";
    * 4.4 "A part of a dataset is itself a void:Dataset" (range of `void:subset`);
    * 4.5 "void:classPartition and void:propertyPartition are subproperties of void:subset";
    * 5.1 "void:target has subproperties void:subjectsTarget and void:objectsTarget"; "A linkset
      may not have more than one void:subjectsTarget. A linkset may not have more than one
      void:objectsTarget" (functional);
    * 6.5 "void:Dataset is a superclass of sd:Dataset and of sd:Graph";
    * 2.1 "foaf:homepage is an Inverse Functional Property" (a FOAF axiom the text relies on);
    * 6.3 a backlink "points from an RDF document URI to a void:Dataset URI using the
      void:inDataset property" (range). -/
def voidDoc : Ontology :=
  [.subClassOf "void:Linkset" (.named "void:Dataset"),
   .domain "void:feature" (.named "void:Dataset"),
   .range "void:feature" (.named "void:TechnicalFeature"),
   .subClassOf "http://www.w3.org/ns/formats/vocab-data/Format" (.named "void:TechnicalFeature"),
   .classAssertion "formats:N3" "http://www.w3.org/ns/formats/vocab-data/Format",
   .classAssertion "formats:N-Triples" "http://www.w3.org/ns/formats/vocab-data/Format",
   .classAssertion "formats:RDF_XML" "http://www.w3.org/ns/formats/vocab-data/Format",
   .classAssertion "formats:RDFa" "http://www.w3.org/ns/formats/vocab-data/Format",
   .classAssertion "formats:Turtle" "http://www.w3.org/ns/formats/vocab-data/Format",
   .range "void:subset" (.named "void:Dataset"),
   .subPropertyOf (.named "void:classPartition") (.named "void:subset"),
   .subPropertyOf (.named "void:propertyPartition") (.named "void:subset"),
   .subPropertyOf (.named "void:subjectsTarget") (.named "void:target"),
   .subPropertyOf (.named "void:objectsTarget") (.named "void:target"),
   .functional "void:subjectsTarget",
   .functional "void:objectsTarget",
   .subClassOf "sd:Dataset" (.named "void:Dataset"),
   .subClassOf "sd:Graph" (.named "void:Dataset"),
   .inverseFunctional "foaf:homepage",
   .range "void:inDataset" (.named "void:Dataset")]

/-- The statements of the prose that are not in the VoID file. -/
def docNotInFile : Ontology := voidDoc.filter fun ax => !voidFile.contains ax

/-- Document and file compared: the prose axioms missing from the file are exactly the format
    class and its instances (2.6), the SPARQL Service Description alignment (6.5) and the FOAF
    axiom (2.1); everything else the prose states is literally an axiom of the file. -/
theorem docNotInFile_eq : docNotInFile =
    [.subClassOf "http://www.w3.org/ns/formats/vocab-data/Format" (.named "void:TechnicalFeature"),
     .classAssertion "formats:N3" "http://www.w3.org/ns/formats/vocab-data/Format",
     .classAssertion "formats:N-Triples" "http://www.w3.org/ns/formats/vocab-data/Format",
     .classAssertion "formats:RDF_XML" "http://www.w3.org/ns/formats/vocab-data/Format",
     .classAssertion "formats:RDFa" "http://www.w3.org/ns/formats/vocab-data/Format",
     .classAssertion "formats:Turtle" "http://www.w3.org/ns/formats/vocab-data/Format",
     .subClassOf "sd:Dataset" (.named "void:Dataset"),
     .subClassOf "sd:Graph" (.named "void:Dataset"),
     .inverseFunctional "foaf:homepage"] := by
  decide +kernel

/-- An axiom that is an element of an ontology is entailed by it. -/
theorem entails_of_mem (o : Ontology) (ax : Axiom) (h : ax ∈ o) : OntEntails o ax :=
  fun _ _ hm => hm ax h

/-- The file entails every prose axiom that is not in `docNotInFile`. -/
theorem file_entails_doc : ∀ ax ∈ voidDoc, ax ∉ docNotInFile → OntEntails voidFile ax := by
  intro ax hax hn
  apply entails_of_mem
  have : voidFile.contains ax = true := by
    unfold docNotInFile at hn
    simp only [List.mem_filter, not_and, Bool.not_eq_true'] at hn
    have := hn hax
    revert this; cases voidFile.contains ax <;> simp
  exact List.elem_iff.mp this

/-- The ontology used to check the examples: the file plus the prose axioms. -/
def voidAll : Ontology := voidFile ++ voidDoc

/-! ## The VoID file: declarations, and the two copies compared -/

/-- Classes declared by the file. -/
theorem file_classes : voidFile.classes =
    ["void:Dataset", "void:Linkset", "void:TechnicalFeature", "void:DatasetDescription"] := by
  decide +kernel

/-- Number of properties declared by the file. -/
theorem file_props_count : voidFile.props.length = 27 := by decide +kernel

/-- The non-declaration axioms of the two copies of the file (2022 snapshot of the redirect
    target, LOV copy of 2011-03-06) are the same set. -/
def nonDecl (o : Ontology) : Ontology := o.filter fun ax => match ax with
  | .declClass _ => false
  | .declProp _ _ => false
  | .classAssertion _ "rdfs:Class" => false
  | _ => true

theorem copies_same_axioms :
    (nonDecl voidFile).all (fun ax => (nonDecl voidFileLov).contains ax) = true ∧
    (nonDecl voidFileLov).all (fun ax => (nonDecl voidFile).contains ax) = true := by
  decide +kernel

/-- Observation: the 2022 copy declares `void:uriRegexPattern` with the type
    `rdf:DatatypeProperty`, a term that the RDF vocabulary does not define; the 2011 copy
    declares it an `rdf:Property`. -/
theorem uriRegexPattern_declarations :
    voidFile.contains (.declProp "void:uriRegexPattern" (.other "rdf:DatatypeProperty")) = true ∧
    voidFileLov.contains (.declProp "void:uriRegexPattern" .rdfProperty) = true := by
  decide +kernel

/-! ## 8. Index tables compared with the file and the body -/

/-- The index lists exactly the terms the file declares (4 classes, 27 properties). -/
theorem index_terms :
    (indexRows.map (·.1)).all (fun t => voidFile.classes.contains t || voidFile.props.contains t) = true ∧
    (voidFile.classes ++ voidFile.props).all (fun t => (indexRows.map (·.1)).contains t) = true ∧
    indexRows.length = 31 := by
  decide +kernel

/-- A row whose "Details" section does not mention the term. -/
def detailsMismatch : List (IRI × String) :=
  (indexRows.filter fun r =>
    !((sectionTerms.lookup r.2.2).getD []).contains r.1).map fun r => (r.1, r.2.2)

/-- Observation: two rows point to section 2.5 ("Categorizing datasets by subject"), but the
    terms are introduced in 2.6 ("Technical features"). -/
theorem detailsMismatch_eq :
    detailsMismatch = [("void:TechnicalFeature", "2.5"), ("void:feature", "2.5")] := by
  decide +kernel

/-- Comparison of an index description with the file's `rdfs:comment`. -/
inductive DescCmp where
  | same | tablePrefix | differs | noComment
  deriving DecidableEq, Repr

def descCmp (r : IRI × String × String) : DescCmp :=
  match voidFileComments.lookup r.1 with
  | none => .noComment
  | some c => if c = r.2.1 then .same else if c.startsWith r.2.1 then .tablePrefix else .differs

def rowsWith (k : DescCmp) : List IRI := (indexRows.filter fun r => descCmp r = k).map (·.1)

/-- The index descriptions against the file comments (the table is not normative, so these
    are differences of wording only). -/
theorem index_descriptions :
    rowsWith .same = ["void:Dataset", "void:DatasetDescription", "void:Linkset",
      "void:TechnicalFeature", "void:class", "void:classPartition", "void:dataDump",
      "void:entities", "void:inDataset", "void:openSearchDescription", "void:property",
      "void:propertyPartition", "void:triples"] ∧
    rowsWith .tablePrefix = ["void:classes", "void:distinctObjects", "void:distinctSubjects",
      "void:properties", "void:rootResource"] ∧
    rowsWith .differs = ["void:documents", "void:objectsTarget", "void:subjectsTarget",
      "void:target", "void:uriLookupEndpoint", "void:uriRegexPattern", "void:uriSpace",
      "void:vocabulary"] ∧
    rowsWith .noComment = ["void:exampleResource", "void:feature", "void:linkPredicate",
      "void:sparqlEndpoint", "void:subset"] := by
  decide +kernel

/-! ## 4.3 Vocabulary URI of a term -/

/-- Position after the last '/' or '#' (0 if none). -/
def afterLastSep (cs : List Char) : Nat :=
  (cs.zipIdx.foldl (fun acc (c, k) => if c = '/' ∨ c = '#' then k + 1 else acc) 0)

/-- 4.3 algorithm: "Strip the local name, that is, remove everything after the last '/' or '#'.
    If the URI now ends in a '#', then also remove this trailing hash. (If it ends in a slash,
    the slash is kept.)" -/
def vocabularyURI (term : String) : String :=
  let cs := term.toList
  let kept := cs.take (afterLastSep cs)
  let kept := if kept.getLast? = some '#' then kept.dropLast else kept
  String.ofList kept

/-- The table of 4.3 ("Finding the vocabulary URI from an example term URI"). -/
theorem vocabularyURI_table :
    vocabularyURI "http://purl.org/dc/terms/title" = "http://purl.org/dc/terms/" ∧
    vocabularyURI "http://rdfs.org/sioc/ns#Post" = "http://rdfs.org/sioc/ns" := by
  decide +kernel

/-- The FOAF value of the example in 4.3 is the vocabulary URI of a FOAF term, and the VoID
    vocabulary URI is the one the namespace document is published at. -/
theorem vocabularyURI_examples :
    vocabularyURI "http://xmlns.com/foaf/0.1/Person" = "http://xmlns.com/foaf/0.1/" ∧
    vocabularyURI "http://rdfs.org/ns/void#Dataset" = "http://rdfs.org/ns/void" := by
  decide +kernel

/-- 4.3: "Every value of void:vocabulary must be a URI": the check lists literal or blank-node
    values. -/
def vocabularyNotURI (g : Graph) : List Triple :=
  g.filter fun t => t.p == "void:vocabulary" && !t.o.isIri

/-! ## 4.2 URI patterns -/

/-- 4.2: "To obtain an equivalent regular expression from a void:uriSpace URI, prepend it with
    the '^' character and escape any of the characters '.()[]+*?$' with a backslash." -/
def uriSpaceToRegex (s : String) : String :=
  "^" ++ String.join (s.toList.map fun c =>
    if ".()[]+*?$".toList.contains c then "\\" ++ c.toString else c.toString)

/-- The value of a literal object of `p` on subject `s`. -/
def litValue (g : Graph) (s : Term) (p : IRI) : Option String :=
  (g.objs s p).findSome? fun o => match o with
    | .lit lex _ _ => some lex
    | _ => none

/-- The pattern of the example in 4.2 is "equivalent to the void:uriSpace example above": the
    conversion of the uriSpace value of the first example gives exactly the (Turtle-unescaped)
    pattern of the second. -/
theorem uriSpace_regex_example :
    (litValue voidEx_4_2a (.iri ":DBpedia") "void:uriSpace").map uriSpaceToRegex =
      litValue voidEx_4_2b (.iri ":DBpedia") "void:uriRegexPattern" ∧
    litValue voidEx_4_2b (.iri ":DBpedia") "void:uriRegexPattern" =
      some "^http://dbpedia\\.org/resource/" := by
  decide +kernel

/-- 4.2 Note: "The value of void:uriSpace is an RDF literal": the check lists non-literal
    values. -/
def uriSpaceNotLiteral (g : Graph) : List Triple :=
  g.filter fun t => t.p == "void:uriSpace" && !t.o.isLit

/-- 4.2 semantics of `void:uriSpace`: "all entity URIs in a dataset start with a given string". -/
def UriSpaceHolds (entities : List String) (space : String) : Prop :=
  ∀ e ∈ entities, space.isPrefixOf e

/-- PARAMETER: matching of XML Schema regular expressions ("The pattern should use the same
    regular expression syntax as SPARQL, which uses the syntax definition of XML Schema 2";
    "The regular expression must match somewhere in the URI").  Delegated to [XSD] Appendix F
    and SPARQL REGEX; `test pat s` says the pattern finds a match somewhere in `s`. -/
structure RegexEngine where
  test : String → String → Bool

/-- 4.2 semantics of `void:uriRegexPattern`: the pattern finds a match in the URIs of the dataset's
    entities. -/
def UriRegexHolds (R : RegexEngine) (entities : List String) (pat : String) : Prop :=
  ∀ e ∈ entities, R.test pat e = true

/-- Assumption stated in the 4.2 note: the conversion gives an "equivalent" regular expression,
    i.e. for a regex engine that implements XSD regular expressions, prefix and pattern agree.
    Recorded as a hypothesis that a concrete engine must satisfy, not proved (no regex engine
    is modelled). -/
def ConversionCorrect (R : RegexEngine) : Prop :=
  ∀ space uri, R.test (uriSpaceToRegex space) uri = String.isPrefixOf space uri

theorem uriSpace_regex_agree (R : RegexEngine) (h : ConversionCorrect R) (ents : List String)
    (space : String) : UriSpaceHolds ents space ↔ UriRegexHolds R ents (uriSpaceToRegex space) := by
  unfold UriSpaceHolds UriRegexHolds
  constructor
  · intro hs e he; rw [h]; exact hs e he
  · intro hr e he; have := hr e he; rw [h] at this; exact this

/-! ## 3.5 URI lookup and 7.2 well-known URI -/

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- Percent-encoding ("Urlencode the URI"), for ASCII characters: unreserved characters of
    RFC 3986 are kept, every other character is written %XX (SIMPLIFIED: non-ASCII characters
    would first need UTF-8 encoding, which is not modelled). -/
def urlencode (s : String) : String :=
  String.join (s.toList.map fun c =>
    if c.isAlphanum ∨ c = '-' ∨ c = '.' ∨ c = '_' ∨ c = '~' then c.toString
    else "%" ++ (hexDigit (c.toNat / 16)).toString ++ (hexDigit (c.toNat % 16)).toString)

/-- 3.5 steps 1-2: "Take the URI of an entity E ... Urlencode the URI, and append it to the
    dataset's URI lookup endpoint". -/
def lookupURI (endpoint entity : String) : String := endpoint ++ urlencode entity

theorem lookupURI_sindice :
    lookupURI "http://api.sindice.com/v2/search?qt=term&q=" "http://dbpedia.org/resource/Berlin" =
      "http://api.sindice.com/v2/search?qt=term&q=http%3A%2F%2Fdbpedia.org%2Fresource%2FBerlin" := by
  decide +kernel

/-- 7.2: "The URI /.well-known/void on any Web server is registered by this specification". -/
def wellKnownVoid (host : String) : String := "http://" ++ host ++ "/.well-known/void"

theorem wellKnown_example :
    wellKnownVoid "www.example.com" = "http://www.example.com/.well-known/void" := by
  decide +kernel

/-- PARAMETER: the Web as seen by an HTTP client (HTTP is delegated to RFC 2616). -/
inductive Response where
  | ok (body : String)
  | redirect (code : Nat) (location : String)
  | fail (code : Nat)
  deriving DecidableEq, Repr

/-- 7.2: "Clients accessing this well-known URI MUST handle HTTP redirects."  A client that
    follows redirects (any 3xx code; "The most appropriate HTTP redirect code is 302"), with a
    bound on the number of redirects (modelling note: the fuel). -/
def fetchFollowing (web : String → Response) : Nat → String → Option String
  | 0, _ => none
  | n + 1, u =>
    match web u with
    | .ok body => some body
    | .redirect _ loc => fetchFollowing web n loc
    | .fail _ => none

/-- A redirect chain of length `k` from `u` to a document. -/
def Chain (web : String → Response) : Nat → String → String → Prop
  | 0, u, body => web u = .ok body
  | k + 1, u, body => ∃ c loc, web u = .redirect c loc ∧ Chain web k loc body

/-- A client following redirects reaches the VoID file at the end of any redirect chain that
    is shorter than its fuel. -/
theorem fetch_follows_chain (web : String → Response) :
    ∀ k u body, Chain web k u body → ∀ n, k < n → fetchFollowing web n u = some body := by
  intro k
  induction k with
  | zero =>
    intro u body h n hn
    match n, hn with
    | n + 1, _ => simp only [fetchFollowing]; rw [show web u = .ok body from h]
  | succ k ih =>
    intro u body h n hn
    obtain ⟨c, loc, hw, hc⟩ := h
    match n, hn with
    | n + 1, hn =>
      simp only [fetchFollowing]; rw [hw]
      exact ih loc body hc n (by omega)

/-- The example of 7.2 with a 302 redirect to the VoID file. -/
example : fetchFollowing
    (fun u => if u = "http://www.example.com/.well-known/void" then
                .redirect 302 "http://www.example.com/void.ttl"
              else if u = "http://www.example.com/void.ttl" then .ok "VOID" else .fail 404)
    5 (wellKnownVoid "www.example.com") = some "VOID" := by decide +kernel

/-- A client that does not follow redirects fails on such a server: why the MUST matters. -/
def fetchNoRedirect (web : String → Response) (u : String) : Option String :=
  match web u with
  | .ok body => some body
  | _ => none

example : fetchNoRedirect
    (fun u => if u = "http://www.example.com/.well-known/void" then
                .redirect 302 "http://www.example.com/void.ttl" else .ok "VOID")
    (wellKnownVoid "www.example.com") = none := by decide +kernel

/-- 7.2: "The VoID file accessible via the well-known URI should contain descriptions of all RDF
    datasets hosted on the server. This includes any datasets that have resolvable URIs, a SPARQL
    endpoint, a data dump, or any other access mechanism ... whose URI is on the server's
    hostname."  `hostOf` is a PARAMETER (URI parsing, RFC 3986); `hosted` are the access URIs of
    the datasets on the server; the check lists datasets of `hosted` not typed `void:Dataset` in
    the file. -/
def wellKnownMissing (hostOf : String → String) (host : String)
    (hosted : List (String × String)) (voidFile : Graph) : List String :=
  (hosted.filter fun (_, access) => hostOf access == host).filterMap fun (ds, _) =>
    if voidFile.isA (.iri ds) "void:Dataset" then none else some ds

/-! ## 6.3 / 7.1 Backlinks -/

/-- 7.1: "Clients should look for a void:inDataset triple that links the RDF document to the
    dataset". -/
def backlinks (g : Graph) (doc : String) : List Term := g.objs (.iri doc) "void:inDataset"

theorem backlink_7_1 :
    backlinks voidEx_7_1 "http://example.org/document.rdf" = [.iri ":MyDataset"] := by
  decide +kernel

theorem backlink_6_3 :
    backlinks voidEx_6_3 "http://dbpedia.org/data/Berlin" = [.iri ":DBpedia"] := by
  decide +kernel

/-- 6.3: "One should not specify multiple void:inDataset for the same document": documents with
    more than one value. -/
def multipleInDataset (g : Graph) : List Term :=
  Graph.dedup ((g.filter (·.p == "void:inDataset")).filterMap fun t =>
    if (Graph.dedup (g.objs t.s "void:inDataset")).length > 1 then some t.s else none)

/-! ## Constraints of the prose, closed-world checks over a description graph -/

/-- 4.5: "A dataset that is the void:classPartition of another dataset must have exactly one
    void:class property"; likewise `void:propertyPartition` / `void:property`.  The check lists
    partitions violating it (after the closure, so values given through sub-properties count). -/
def partitionViolations (g : Graph) : List (Term × IRI) :=
  let one (part : IRI) (key : IRI) :=
    (Graph.dedup ((g.filter (·.p == part)).map (·.o))).filterMap fun x =>
      if (Graph.dedup (g.objs x key)).length = 1 then none else some (x, key)
  one "void:classPartition" "void:class" ++ one "void:propertyPartition" "void:property"

/-- 5.1: "Every linkset must have exactly two distinct void:targets" (read on the graph closed
    under the file, so that `void:subjectsTarget` / `void:objectsTarget` count as targets). -/
def targetViolations (g : Graph) : List (Term × Nat) :=
  (g.instances "void:Linkset").filterMap fun l =>
    let n := (Graph.dedup (g.objs l "void:target")).length
    if n = 2 then none else some (l, n)

/-- 5.1 and 5.3: at most one `void:subjectsTarget`, one `void:objectsTarget` and one
    `void:linkPredicate` per linkset ("may not have more than one", "should never have more than
    one value"). -/
def atMostOneViolations (g : Graph) : List (Term × IRI) :=
  (g.instances "void:Linkset").flatMap fun l =>
    ["void:subjectsTarget", "void:objectsTarget", "void:linkPredicate"].filterMap fun p =>
      if (Graph.dedup (g.objs l p)).length ≤ 1 then none else some (l, p)

/-- 2.2: creator, publisher, contributor and source "should be described as an RDF resource,
    rather than just providing the name as a literal"; date, created, issued and modified
    "should be formatted and data-typed as an xsd:date". -/
def dublinCoreViolations (g : Graph) : List Triple :=
  g.filter fun t =>
    (["dcterms:creator", "dcterms:publisher", "dcterms:contributor", "dcterms:source"].contains t.p
      && t.o.isLit) ||
    (["dcterms:date", "dcterms:created", "dcterms:issued", "dcterms:modified"].contains t.p &&
      match t.o with
      | .lit _ dt _ => dt != "xsd:date"
      | _ => true)

/-- 6.4: "one should not use the dump's download URL as a void:Dataset": dump URLs typed
    `void:Dataset`. -/
def dumpAsDataset (g : Graph) : List Term :=
  ((g.filter (·.p == "void:dataDump")).map (·.o)).filter fun d => g.isA d "void:Dataset"

/-- 3.3 Note: "The void:dataDump property should not be used for linking to a download web page."
    Whether a URL is a dump file or a web page is a PARAMETER (`isDumpFile`). -/
def dumpNotFile (isDumpFile : String → Bool) (g : Graph) : List Triple :=
  g.filter fun t => t.p == "void:dataDump" && match t.o with
    | .iri u => !isDumpFile u
    | _ => true

/-- 6.1: "The use of blank nodes for void:Dataset and void:Linkset instances is generally
    discouraged ... a blank node can be acceptable, for example when subsets and partitions are
    defined solely for the purpose of expressing statistics": blank-node datasets that are not
    the object of a subset or partition triple. -/
def discouragedBlankDatasets (g : Graph) : List Term :=
  Graph.dedup ((g.instances "void:Dataset").filter fun d =>
    match d with
    | .bnode _ => !(g.any fun t => t.o == d &&
        ["void:subset", "void:classPartition", "void:propertyPartition"].contains t.p)
    | _ => false)

/-- 6.2: "If the VoID file describes a single dataset, then foaf:primaryTopic should be used. If
    the file describes several datasets of equal importance, then foaf:topic should be used."
    Returns the descriptions that describe exactly one dataset with `foaf:topic` only. -/
def primaryTopicViolations (g : Graph) : List Term :=
  (g.instances "void:DatasetDescription").filter fun d =>
    g.objs d "foaf:primaryTopic" == [] && (Graph.dedup (g.objs d "foaf:topic")).length == 1

/-- All the closed-world checks of the prose, on the closure of `g` under file and prose
    axioms, with the number of findings of each. -/
def proseChecks (g : Graph) : List Nat :=
  let c := closureNoDR voidAll g
  [(partitionViolations c).length, (targetViolations c).length, (atMostOneViolations c).length,
   (dublinCoreViolations g).length, (dumpAsDataset c).length, (vocabularyNotURI g).length,
   (uriSpaceNotLiteral g).length, (multipleInDataset g).length,
   (discouragedBlankDatasets c).length, (primaryTopicViolations c).length]

end Owl2Verify.SemWeb.Full.VoidDqv.Void
