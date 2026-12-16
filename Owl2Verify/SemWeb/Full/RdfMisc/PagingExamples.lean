import Owl2Verify.SemWeb.Full.RdfMisc.Paging

/-!
  Owl2Verify.SemWeb.Full.RdfMisc.PagingExamples

  LDP Paging 1.0, the message exchanges of Section 4 (Examples 1-11), Section 7.2.1
  (Examples 12-15) and Appendix A (Examples 16-17), as data, checked against the clauses of
  `RdfMisc.Paging`; the reference server and client run on the customer-relations resource.
  Prefixes and relative IRIs of the Turtle bodies are expanded by hand; literals are written
  as their Turtle text.
-/

namespace Owl2Verify.SemWeb.Full.RdfMisc.Paging

def cr : String := "http://example.org/customer-relations"
def o (n : String) : String := "http://example.org/ontology/" ++ n
def foaf (n : String) : String := "http://xmlns.com/foaf/0.1/" ++ n
def dct (n : String) : String := "http://purl.org/dc/terms/" ++ n
def rdfType : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
def crH (n : String) : String := cr ++ "#" ++ n

/-- The description of one customer (Examples 2, 6, 8). -/
def person (n name : String) (statuses : List String) : List PTriple :=
  [(crH n, rdfType, foaf "Person")] ++ statuses.map (fun s => (crH n, o "status", o s)) ++
  [(crH n, foaf "name", "\"" ++ name ++ "\"")]

def john := person "JohnZSmith" "John Z. Smith" ["ActiveCustomer"]
def betty := person "BettyASmith" "Betty A. Smith" ["PreviousCustomer"]
def joan := person "JoanRSmith" "Joan R. Smith" ["PotentialCustomer"]
def glen := person "GlenWSmith" "Glen W. Smith" ["ActiveCustomer", "GoldCustomer"]
def alfred := person "AlfredESmith" "Alfred E. Smith" ["ActiveCustomer", "BronzeCustomer"]

def clientT (n : String) : PTriple := (cr, o "client", crH n)

/-- Example 2: the whole customer-relations graph. -/
def ex2Body : List PTriple :=
  [(cr, rdfType, o "CustomerRelations"),
   (cr, dct "title", "\"The customer information for Example Co.\""),
   clientT "JohnZSmith", clientT "BettyASmith", clientT "JoanRSmith", clientT "GlenWSmith",
   clientT "AlfredESmith"] ++ john ++ betty ++ joan ++ glen ++ alfred

/-- Example 6 body: the first page. -/
def ex6Body : List PTriple :=
  [(cr, rdfType, o "CustomerRelations"),
   (cr, dct "title", "\"The customer information for Example Co.\""),
   clientT "JohnZSmith", clientT "BettyASmith", clientT "JoanRSmith"] ++ john ++ betty ++ joan

/-- Example 8 body: the second page. -/
def ex8Body : List PTriple := [clientT "GlenWSmith", clientT "AlfredESmith"] ++ glen ++ alfred

def page1 : Uri := cr ++ "?page1"
def page2 : Uri := cr ++ "?p=2"

/-- Example 3 / 5 / 7: `Prefer: return=representation; max-triple-count="500"`. -/
def pref500 : Prefer := ⟨true, [("max-triple-count", "\"500\"")]⟩

theorem pref500_hint : pref500.hint "max-triple-count" = some 500 ∧ pref500.signalsPaging = true := by
  decide

/-- 5.2.1: "the presence of any of these parameters on the preference, not the preference
    alone": a bare `return=representation` does not signal paging. -/
theorem bare_prefer_no_paging : (⟨true, []⟩ : Prefer).signalsPaging = false := by decide

/-- The paged resource as the examples present it: canonical ETag `customer-relations-v1`,
    pages `?page1` and `?p=2`. -/
def crPaged : PagedResource PTriple := ⟨cr, "customer-relations-v1", [(page1, ex6Body), (page2, ex8Body)]⟩

/-- Example 4: `303 See Other` with the first page as `Location`. -/
def ex4 : Response PTriple := { status := 303, location := some page1 }

/-- Example 6 (first page response). -/
def ex6 : Response PTriple :=
  { status := 200, etag := some "_87e52ce291112", body := ex6Body,
    links := [⟨ldp "Resource", "type", []⟩, ⟨ldp "Page", "type", []⟩, ⟨page2, "next", []⟩,
      ⟨cr, "canonical", [("etag", "customer-relations-v1")]⟩] }

/-- Example 8 (last page response). -/
def ex8 : Response PTriple :=
  { status := 200, etag := some "8_7e52ce291112", body := ex8Body,
    links := [⟨ldp "Resource", "type", []⟩, ⟨ldp "Page", "type", []⟩,
      ⟨cr, "canonical", [("etag", "customer-relations-v1")]⟩] }

/-- Examples 3-8 satisfy 6.2.6, 6.2.8, 6.2.12, 6.2.13, 6.2.15, 6.2.16 and 6.2.20 for the page
    sequence they describe. -/
theorem ex4_ex6_ex8_conform :
    c626should crPaged ⟨cr, some pref500⟩ ex4 = true ∧
    (c628 crPaged ⟨page1, some pref500⟩ ex6 && c6212 crPaged ⟨page1, some pref500⟩ ex6 &&
      c6213 crPaged ⟨page1, some pref500⟩ ex6 && c6215 crPaged ⟨page1, some pref500⟩ ex6 &&
      c6216 crPaged ⟨page1, some pref500⟩ ex6 &&
      c6220 ["max-triple-count"] (fun _ b => b.length) ⟨page1, some pref500⟩ ex6) = true ∧
    (c628 crPaged ⟨page2, some pref500⟩ ex8 && c6212 crPaged ⟨page2, some pref500⟩ ex8 &&
      c6213 crPaged ⟨page2, some pref500⟩ ex8 && c6215 crPaged ⟨page2, some pref500⟩ ex8 &&
      c6216 crPaged ⟨page2, some pref500⟩ ex8) = true := by
  decide +kernel

/-- 6.2.4: Example 6 respects every hint LDP Paging defines (only `max-triple-count` is sent). -/
theorem ex6_respects_hints :
    c624 (fun _ b => b.length) ⟨page1, some pref500⟩ ex6 = true := by
  decide +kernel

/-- 4.2: "it is assured that the merged response representations are equivalent to what it
    would have received had the server provided the entire representation": the two page
    bodies hold exactly the triples of Example 2 (and 6.2.7 holds for the static traversal). -/
theorem ex6_ex8_merge_eq_ex2 :
    (ex2Body.all (fun t => (ex6Body ++ ex8Body).contains t) &&
     (ex6Body ++ ex8Body).all (fun t => ex2Body.contains t)) = true ∧
    c627b [(ex2Body, ex6Body), (ex2Body, ex8Body)] = true := by
  decide +kernel

/-- 6.2.8 asks for an etag parameter "identical to the ETag of the paged resource".  Taking the
    paged resource's ETag from Example 2 (`"_87e52ce291112"`), the canonical links of
    Examples 6 and 8 (`customer-relations-v1`) violate 6.2.8 (see Observations). -/
theorem ex6_etag_mismatch :
    c628 ⟨cr, "_87e52ce291112", [(page1, ex6Body), (page2, ex8Body)]⟩ ⟨page1, some pref500⟩ ex6
      = false := by
  decide +kernel

/-- Examples 9-11 (4.3): the optional first / last / previous page links are correct paging
    links (`<>` is the Request-URI). -/
theorem ex9_ex10_ex11 :
    crPaged.isFirstLink ⟨page1, "first", []⟩ = true ∧ crPaged.isLastLink ⟨page2, "last", []⟩ = true ∧
    crPaged.isPrevLink page2 ⟨page1, "prev", []⟩ = true ∧
    crPaged.isLastLink ⟨page2, "last", []⟩ = true := by
  decide +kernel

/-- Forward and backward traversal of the example sequence. -/
theorem ex_traversals :
    forwardTraversal crPaged.uris 5 page1 = [page1, page2] ∧
    backwardTraversal crPaged.uris 5 page2 = [page2, page1] := by
  decide +kernel

/-! ## The reference server and client on the customer-relations resource -/

/-- The reference server with page size 14 (`?page1`, `?p=2`, as in the examples). -/
def crServer : ServerConfig PTriple :=
  ⟨cr, "customer-relations-v1", ex6Body ++ ex8Body,
    fun i => if i = 0 then page1 else cr ++ "?p=" ++ toString (i + 1), 14⟩

/-- The reference server splits the state into exactly the two pages of Examples 6 and 8. -/
theorem crServer_pages : (crServer.paged (some pref500)).pages = crPaged.pages := by
  decide +kernel

/-- The reference server's responses satisfy every checked clause on the paged resource and
    on both pages. -/
theorem crServer_conforms :
    let R := crServer.paged (some pref500)
    let reqs : List Request := [⟨cr, some pref500⟩, ⟨page1, some pref500⟩, ⟨page2, some pref500⟩]
    reqs.all (fun q => c626should R q (serve crServer q) && c628 R q (serve crServer q) &&
      c6212 R q (serve crServer q) && c6213 R q (serve crServer q) &&
      c6215 R q (serve crServer q) && c6216 R q (serve crServer q) &&
      optionalLinksCorrect R q (serve crServer q) &&
      c6220 ["max-triple-count"] (fun _ b => b.length) q (serve crServer q)) = true := by
  decide +kernel

/-- Without paging hints the server answers 200 with the whole state (6.2.6, SHOULD NOT
    initiate paging). -/
theorem crServer_no_hint :
    (serve crServer ⟨cr, some ⟨true, []⟩⟩).status = 200 ∧
    c626should (crServer.paged none) ⟨cr, none⟩ (serve crServer ⟨cr, none⟩) = true := by
  decide +kernel

/-- The reference client against the reference server: it follows the 303 (Example 4),
    retrieves both pages, recovers the whole state, and sees one canonical ETag. -/
theorem client_end_to_end :
    (match clientGet (serve crServer) pref500 10 cr with
     | .paged us body unchanged =>
        decide (us = [page1, page2]) && body == ex6Body ++ ex8Body && unchanged
     | _ => false) = true := by
  decide +kernel

/-- 5.1.1 for the reference client's requests. -/
theorem client_requests_advertise :
    c511 [⟨cr, some pref500⟩, ⟨page1, some pref500⟩, ⟨page2, some pref500⟩] = true := by decide

/-! ## 7.2.1 Examples 12-15: an ordered container -/

def ac : String := "http://example.org/netWorth/nw1/assetContainer/"
def nw1 : String := "http://example.org/netWorth/nw1"
def acp1 : Uri := ac ++ "?p=1"
def acp2 : Uri := ac ++ "?p=2"
def sortedSeq : Uri := ac ++ "sortedSequence/"

/-- The container triples of Examples 13 and 14 (up to `ldp:contains`). -/
def acHead : List PTriple :=
  [(ac, rdfType, ldp "DirectContainer"), (ac, dct "title", "\"The assets of JohnZSmith\""),
   (ac, ldp "membershipResource", nw1), (ac, ldp "hasMemberRelation", o "asset"),
   (ac, ldp "insertedContentRelation", ldp "MemberSubject"),
   (ac, ldp "contains", ac ++ "a1"), (ac, ldp "contains", ac ++ "a2"),
   (ac, ldp "contains", ac ++ "a3"),
   (nw1, rdfType, o "NetWorth"), (nw1, o "asset", ac ++ "a1"), (nw1, o "asset", ac ++ "a3"),
   (nw1, o "asset", ac ++ "a2")]

def asset (n cls value : String) : List PTriple :=
  [(ac ++ n, rdfType, o cls), (ac ++ n, o "marketValue", value)]

/-- The sort-criteria triples of Example 14 (after the second `@base`). -/
def criteriaG : List PTriple :=
  [(sortedSeq, ldp "pageSortCriteria", "_:l0"), ("_:l0", rdfFirst, sortedSeq ++ "#Sort-o.marketValue-Ascending"),
   ("_:l0", rdfRest, rdfNil),
   (sortedSeq ++ "#Sort-o.marketValue-Ascending", rdfType, ldp "pageSortCriterion"),
   (sortedSeq ++ "#Sort-o.marketValue-Ascending", ldp "pageSortOrder", ldp "Ascending"),
   (sortedSeq ++ "#Sort-o.marketValue-Ascending", ldp "pageSortPredicate", o "marketValue")]

def ex14Body : List PTriple := acHead ++ asset "a1" "Stock" "100.00" ++ criteriaG
def ex15Body : List PTriple := asset "a2" "Cash" "505.00" ++ asset "a3" "RealEstateHolding" "100.00"

def ex14 : Response PTriple :=
  { status := 200, etag := some "_87e52ff291112", body := ex14Body,
    links := [⟨ldp "Resource", "type", []⟩, ⟨ldp "Page", "type", []⟩, ⟨acp2, "next", []⟩,
      ⟨ac, "canonical", [("etag", "v1")]⟩, ⟨sortedSeq, ldp "pageSequence", []⟩] }

def ex15 : Response PTriple :=
  { status := 200, etag := some "_87e52ff291112", body := ex15Body,
    links := [⟨ldp "Resource", "type", []⟩, ⟨ldp "Page", "type", []⟩,
      ⟨ac ++ "?pageSortOrder", "prev", []⟩,
      ⟨ac, "canonical", [("etag", "v1")]⟩, ⟨sortedSeq, ldp "pageSequence", []⟩] }

/-- The asset container's page sequence, the first page being `?p=1` (7.2.1: "Had the server
    responded instead with a redirect to a first page .../?p=1"). -/
def acPaged : PagedResource PTriple := ⟨ac, "v1", [(acp1, ex14Body), (acp2, ex15Body)]⟩

/-- The criteria resource of Example 14 reads as one ascending criterion on `o:marketValue`
    without collation (7.3.2-7.3.6), and both pages carry the same pageSequence link (7.3.1). -/
theorem ex14_criteria :
    readCriteria criteriaG sortedSeq =
      some [⟨sortedSeq ++ "#Sort-o.marketValue-Ascending", o "marketValue", ldp "Ascending", none⟩] ∧
    c732 ex14 criteriaG = true ∧ c731 [ex14, ex15] = true ∧
    c736 (fun _ => false) [⟨sortedSeq ++ "#Sort-o.marketValue-Ascending", o "marketValue",
      ldp "Ascending", none⟩] = true := by
  decide +kernel

/-- Example 13: a 200 response without the `ldp:Page` type link is not a page. -/
theorem ex13_not_page :
    ([⟨ldp "Resource", "type", []⟩, ⟨ldp "DirectContainer", "type", []⟩] : List Link).any
      (fun l => l.rel == "type" && l.target == ldp "Page") = false := by decide

/-- The members of Examples 14-15 with their `o:marketValue` (in hundredths). -/
inductive Asset where
  | a1 | a2 | a3
  deriving DecidableEq, Repr

def marketValue : Asset → Nat
  | .a1 => 10000
  | .a2 => 50500
  | .a3 => 10000

/-- SPARQL ORDER BY on these numeric values (numeric comparison; no collation). -/
def cmpNat (_ : Option Uri) (a b : Nat) : Ordering := compare a b

def ascCrit : List Criterion := [⟨"#Sort-o.marketValue-Ascending", o "marketValue", ldp "Ascending", none⟩]

/-- The member allocation of Examples 14-15 (page 1: a1; page 2: a2, a3) respects the
    ascending criterion (6.2.9, 7.2.1: "the values of o:marketValue all assets on the second
    page are greater than or equal to the values on earlier pages"). -/
theorem ex14_15_ascending :
    orderedAcross (sortLe cmpNat (fun a _ => marketValue a) ascCrit) [[.a1], [.a2, .a3]] = true := by
  decide

/-- The sentence in 7.2.1 "the values of o:marketValue of all assets on the first page are no
    lower than the values on subsequent pages" describes the DESCENDING order, which this
    allocation does not respect (see Observations). -/
theorem ex14_text_descending_fails :
    orderedAcross (fun x y => decide (marketValue x ≥ marketValue y)) [[.a1], [.a2, .a3]] = false := by
  decide

/-- 7.1.1: in Examples 14-15 the membership and containment triple of each member are on the
    same page (both on the first page). -/
theorem ex14_15_c711 :
    c711 (fun m => (nw1, o "asset", ac ++ m)) (fun m => (ac, ldp "contains", ac ++ m))
      ["a1", "a2", "a3"] acPaged = true := by
  decide +kernel

/-- Example 15's previous page link targets `?pageSortOrder`, not the first page `?p=1`: it is
    not a previous page link of the sequence (see Observations). -/
theorem ex15_prev_link_wrong :
    acPaged.isPrevLink acp2 ⟨ac ++ "?pageSortOrder", "prev", []⟩ = false ∧
    optionalLinksCorrect acPaged ⟨acp2, some pref500⟩ ex15 = false := by
  decide +kernel

/-! ## Appendix A, Examples 16-17 -/

/-- Example 16: a next page link encoding the last item seen. -/
def ex16 : Link := ⟨cr ++ "?resumeafter=JoanRSmith", "next", []⟩
/-- Example 17: described as the second page's "previous page link", printed with
    `rel="next"` (see Observations). -/
def ex17 : Link := ⟨cr ++ "?resumebefore=GlenWSmith", "next", []⟩

/-- With the stateless page URIs of Appendix A, Example 16 is a next page link of the first
    page, and Example 17, being `rel="next"`, is not a previous page link of the second. -/
theorem ex16_ex17 :
    let R : PagedResource PTriple :=
      ⟨cr, "v1", [(page1, ex6Body), (cr ++ "?resumeafter=JoanRSmith", ex8Body)]⟩
    R.isNextLink page1 ex16 = true ∧
    R.isPrevLink (cr ++ "?resumeafter=JoanRSmith") ex17 = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.RdfMisc.Paging
