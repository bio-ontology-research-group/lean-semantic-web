import Owl2Verify.SemWeb.Full.Powder.Base

/-!
# POWDER Grouping of Resources: the document's examples and tables, and agreement checks

Expected values come from GROUP (tables 2, 5, 6 and the numbered examples; regular expressions
copied mechanically from the saved text).  The last section compares the operational meaning of
the constraints (GROUP Table 3 and sections 2.1.1-2.5) with the regular-expression templates of
FORMAL 4.2 on small cases, which is where the two readings part.
-/

namespace Owl2Verify.SemWeb.Full.Powder.ExamplesGrouping

open Owl2Verify.SemWeb.Full.Powder

/-- Operational membership with the simple parameters and the lenient engine. -/
def op (s : IriSet) (u : String) : Bool := member asciiParams lenientEngine s u

/-- Membership by the POWDER-BASE regular expressions (lenient engine, no canonicalisation). -/
def viaBase (s : IriSet) (u : String) : Bool :=
  baseMember lenientEngine (irisetToBase asciiParams s) u

/-! ## Section 1 and 2.1: lists and components -/

/-- GROUP 1 / DR 1.2 white-space list processing. -/
theorem tokens_example : tokens "example.org \n              example.com\n" = ["example.org", "example.com"] := by
  decide +kernel

/-- GROUP 2.1 "<includehosts>example.org example.com</includehosts> becomes
(example\.org|example\.com)". -/
theorem list_regex_example :
    listToRegex "example.org \n              example.com\n" = "(example\\.org|example\\.com)" := by
  decide +kernel

/-- GROUP 2.1 Table 2 on the IRI of the figure. -/
theorem table2 : splitIri "http://jdoe@www.example.com:1234/example1/example2?query=help#fragment" =
    { scheme := some "http", userinfo := some "jdoe", host := some "www.example.com",
      port := some "1234", path := "/example1/example2", query := some "query=help",
      fragment := some "fragment" } := by
  decide +kernel

/-! ## 2.1.4 canonicalisation: Tables 5 and 6 -/

/-- Table 5 row 1: percent-encoded UTF-8 is decoded.  The table's output also changes the host
(`example.com` → `www.example.com`), which no step does. -/
theorem table5_row1 :
    (canonicalize asciiParams "http://example.com/staff/Fran%c3%a7ois" == some "http://example.com/staff/François",
     canonicalize asciiParams "http://example.com/staff/Fran%c3%a7ois" == some "http://www.example.com/staff/François") =
    (true, false) := by
  decide +kernel

/-- Table 5 row 2: the table converts `%20` to a space, which 2.1.4.1 forbids ("space
characters (%20) ... must not be converted"); the translation follows the text. -/
theorem table5_row2 :
    (canonicalize asciiParams "http://example.com/my%20doc.doc" == some "http://example.com/my%20doc.doc",
     canonicalize asciiParams "http://example.com/my%20doc.doc" == some "http://www.example.com/my doc.doc") =
    (true, false) := by
  decide +kernel

/-- Table 5 row 3: `%2F` stays. -/
theorem table5_row3 :
    canonicalize asciiParams "http://www.example.com/foo/his%2Fhers" = some "http://www.example.com/foo/his%2Fhers" := by
  decide +kernel

/-- Table 6 rows 2-5. -/
theorem table6_rows2to5 :
    (canonicalize asciiParams "http://www.example.com",
     canonicalize asciiParams "HTTPS://WWW.EXAMPLE.COM/FOO",
     canonicalize asciiParams "http://www.example.com./foo",
     canonicalize asciiParams "http://www.example.com:80/foo") =
    (some "http://www.example.com/", some "https://www.example.com/FOO",
     some "http://www.example.com/foo", some "http://www.example.com/foo") := by
  decide +kernel

/-- Table 6 row 1: `www.example.com` has no authority in RFC 3986 syntax (it is a path), so
"Where the authority is present, but the scheme is absent" does not apply. -/
theorem table6_row1 : canonicalize asciiParams "www.example.com" = some "www.example.com" := by
  decide +kernel

/-- Parameters whose ToASCII knows the one internationalised name of Table 6. -/
def sigmaParams : CanonParams :=
  { asciiParams with
    toAscii := fun s => if s == "sigmaσ.example.org" then some "xn--sigma-kde.example.org"
      else asciiParams.toAscii s }

/-- Table 6 row 6: ToASCII is applied; the table's output lacks the `/` that "If the path is
absent, a path of / is appended" adds. -/
theorem table6_row6 :
    (canonicalize sigmaParams "http://sigmaσ.example.org/" == some "http://xn--sigma-kde.example.org/",
     canonicalize sigmaParams "http://sigmaσ.example.org/" == some "http://xn--sigma-kde.example.org") =
    (true, false) := by
  decide +kernel

/-- GROUP 2.1.4.2 "Behavior if the ToASCII operation fails is undefined": the translation
treats it as no canonical form. -/
theorem toAscii_failure : canonicalize asciiParams "http://sigmaσ.example.org/" = none := by
  decide +kernel

/-- GROUP 2.1.5 data encoding: path prefixes get a leading `/`, hosts lose trailing dots and are
lower-cased. -/
theorem data_encoding :
    (encodeData asciiParams .pathPrefix "foo", encodeData asciiParams .host "Example.COM.") =
    (some "/foo", some "example.com") := by
  decide +kernel

/-! ## Example 2-1 / 2-2 -/

def ex21 : IriSet :=
  [.list .include .schemes "http https", .list .include .hosts "example.org",
   .list .include .pathstartswith "/foo", .list .exclude .pathendswith ".png .jpg"]

/-- Example 2-2: the scheme expression is as printed (line 7). -/
theorem example22_scheme :
    (irisetToBase asciiParams ex21).head? = some (.regex .include "^(http|https)\\:\\/\\/") := by
  decide +kernel

/-- Example 2-2: the host, path-prefix and path-suffix expressions printed there lack the
`\:\/\/` prefix of the Table 4 templates (and write `(:` for `(\:`). -/
theorem example22_others_differ :
    irisetToBase asciiParams ex21 ≠
      [.regex .include "^(http|https)\\:\\/\\/",
       .regex .include "(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]+\\.)?(example\\.org)(:([0-9]+))?\\/",
       .regex .include "(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]*)(\\:([0-9]+))?(\\/foo)",
       .regex .exclude "(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]*)(\\:([0-9]+))?\\/[^\\?\\#]*(\\.png|\\.jpg)($|\\?|\\#)"] := by
  decide +kernel

/-- The printed host expression without the prefix also accepts IRIs whose path contains
`example.org/` (lenient engine), unlike the template. -/
theorem example22_printed_host_meaning :
    (lenientEngine.matchesRe "(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]+\\.)?(example\\.org)(:([0-9]+))?\\/" "http://www.example.com/x/example.org/",
     viaBase [.list .include .hosts "example.org"] "http://www.example.com/x/example.org/") = (true, false) := by
  decide +kernel

/-- Example 2-1, operational meaning and POWDER-BASE meaning agree on a sample. -/
theorem example21_agree :
    ((["https://www.example.org/foo/bar.html", "http://example.org/foo/pic.png", "ftp://example.org/foo",
       "http://example.org/bar/foo"].map fun u => (op ex21 u, viaBase ex21 u)) =
      [(true, true), (false, false), (false, false), (false, false)]) := by
  decide +kernel

/-! ## 2.1.2 query constraints -/

def ex23 : IriSet := [.list .include .hosts "socialnetwork.example.com",
  .querycontains .include "abcdef" (some ',')]

/-- GROUP 2.1.2: with `abcdef` as the value: `?group=12345,id=abcdef` "would not match",
`?abcdef` "would match", `?abcdef=ijklm` "would not match" — operationally and by the template. -/
theorem query_bullets :
    (["http://socialnetwork.example.com/?group=12345,id=abcdef", "http://socialnetwork.example.com/?abcdef",
      "http://socialnetwork.example.com/?abcdef=ijklm"].map fun u => (op ex23 u, viaBase ex23 u)) =
    [(false, false), (true, true), (false, false)] := by
  decide +kernel

/-- Example 2-3/2-4: the delimiter `,` splits the value into two pairs, each a regex. -/
theorem example24_pairs :
    queryRegexes "id=abcdef,group=12345" (some ',') =
      [queryTemplate ',' "id=abcdef".toList, queryTemplate ',' "group=12345".toList] := by
  decide +kernel

/-! ## 2.2 IRI patterns -/

/-- Example 2-5: the exclude pattern gives exactly the printed expression. -/
theorem example25_exclude :
    iriPatternRegex "search.example.com:81" =
      some "^[A-Za-z]+\\:\\/\\/([^\\:\\/\\?\\#\\@]+\\.)*search.example.com\\:81" := by
  decide +kernel

/-- Example 2-5: for `http://example.org` the algorithm gives `)*example.org`; the printed
`)+example.org` would exclude `example.org` itself. -/
theorem example25_include :
    (iriPatternRegex "http://example.org" ==
        some "^http\\:\\/\\/([^\\:\\/\\?\\#\\@]+\\.)*example.org(\\:[0-9]+)?",
     iriPatternRegex "http://example.org" ==
        some "^http\\:\\/\\/([^\\:\\/\\?\\#\\@]+\\.)+example.org(\\:[0-9]+)?") = (true, false) := by
  decide +kernel

/-- GROUP 2.2 "<includehosts>example.com</includehosts> and
<includeiripattern>example.com</includeiripattern> are equivalent": operationally yes on a
sample; via the regular expressions no — the pattern's expression has no boundary after the
host. -/
theorem hosts_vs_iripattern :
    ((["http://example.com/", "http://www.example.com/a", "http://example.com.evil.net/"].map fun u =>
       (op [.list .include .hosts "example.com"] u, op [.iripattern .include "example.com"] u,
        viaBase [.list .include .hosts "example.com"] u, viaBase [.iripattern .include "example.com"] u)) =
     [(true, true, true, true), (true, true, true, true), (false, false, false, true)]) := by
  decide +kernel

/-- FORMAL 4.2.2: an iripattern `localhost:8080` (host with port, no scheme) is read by the
step-1 expression as scheme `localhost` and host `8080`. -/
theorem iripattern_localhost :
    matchIriPatternRe "localhost:8080" = some ⟨"localhost", "8080", ""⟩ := by
  decide +kernel

/-! ## 2.3 regular expressions -/

def ex26Re : String := "^(([^:/?#]+):)//([^:/?#]+.)?example.(org|net)/(foo|bar)"
def ex27Re : String := "^(([^\\:\\/\\?\\#]+)\\:)//([^\\:\\/\\?\\#]+\\.)?example\\.(org|net)/(foo|bar)"

/-- Example 2-6 (unescaped) is well formed XQuery syntax; Example 2-7, the version "properly
written" with the escapes 2.3 asks for (`\:`, `\/`, `\#`), is not. -/
theorem examples26_27_syntax : (strictSyntax ex26Re == .invalid, strictSyntax ex27Re) = (false, .invalid) := by
  decide +kernel

/-- Both mean the intended set under the lenient engine. -/
theorem examples26_27_meaning :
    (lenientEngine.matchesRe ex26Re "http://www.example.org/foo/a", lenientEngine.matchesRe ex27Re "http://www.example.org/foo/a",
     lenientEngine.matchesRe ex27Re "http://www.example.com/foo/a") = (true, true, false) := by
  decide +kernel

/-- Examples 2-8 to 2-10: `https` matches both listed IRIs, `^https$` neither, `^https` only the
first. -/
theorem examples28_210 :
    (["https", "^https$", "^https"].map fun r =>
      (lenientEngine.matchesRe r "https://www.example.org/page.html",
       lenientEngine.matchesRe r "http://www.example.org/why_we_use_https.html")) =
    [(true, true), (false, false), (true, false)] := by
  decide +kernel

/-! ## 2.5 resources -/

def ex212 : IriSet := [.list .include .hosts "example.org",
  .list .exclude .resources "http://www.example.org/stylesheet.css http://www.example.org/jslib.js"]

/-- Example 2-13: the exclude expression is as printed (line 19). -/
theorem example213 :
    (irisetToBase asciiParams ex212).getLast? =
      some (.regex .exclude "^(http\\:\\/\\/www\\.example\\.org\\/stylesheet\\.css|http\\:\\/\\/www\\.example\\.org\\/jslib\\.js)$") := by
  decide +kernel

/-- Example 2-12 meaning: everything on example.org except the two listed resources. -/
theorem example212_meaning :
    ((["http://www.example.org/stylesheet.css", "http://www.example.org/index.html"].map fun u =>
      (op ex212 u, viaBase ex212 u)) = [(false, false), (true, true)]) := by
  decide +kernel

/-! ## 1.2 / 2.6 the empty IRI set -/

/-- GROUP 1.2 "if D_IS = ∅, then IS = ∅", whereas an IRI set with no regular expressions has
the empty intersection (every IRI) as its POWDER-BASE / POWDER-S meaning. -/
theorem empty_iriset : (op [] "http://example.org/", baseMember lenientEngine [] "http://example.org/") = (false, true) := by
  decide +kernel

/-! ## Where the operational reading and the templates part -/

/-- (a) The templates are not anchored: `\:\/\/` can match inside the query, so a host
constraint is satisfied by `://example.com/` in a query string. -/
theorem disagree_unanchored :
    (op [.list .include .hosts "example.com"] "http://evil.example.net/?r=://example.com/",
     viaBase [.list .include .hosts "example.com"] "http://evil.example.net/?r=://example.com/") = (false, true) := by
  decide +kernel

/-- (b) GROUP 2.1.5 default ports: `http://www.example.com/` IS in `includeports 80`; the ports
template needs an explicit port (and 2.1.4.2 removes a default port). -/
theorem disagree_default_port :
    (op [.list .include .ports "80"] "http://www.example.com/",
     viaBase [.list .include .ports "80"] "http://www.example.com/") = (true, false) := by
  decide +kernel

/-- (c) Table 3 gives `includehosts` the rule endsWith on the host string, which accepts
`badexample.com` for `example.com`; the template and DR 2.1 ("as its last two components")
work label by label. -/
theorem disagree_host_suffix :
    (op [.list .include .hosts "example.com"] "http://badexample.com/",
     viaBase [.list .include .hosts "example.com"] "http://badexample.com/",
     hostEndsWithLabels "badexample.com".toList "example.com".toList) = (true, false, false) := by
  decide +kernel

/-- (d) `excludequerycontains` with two pairs: as the complement of the include constraint
(GROUP 2.6) an IRI with only one of the pairs is in the set; FORMAL 4.2.1 makes one
`excluderegex` per pair, which excludes it. -/
theorem disagree_exclude_query :
    (op [.list .include .hosts "example.com", .querycontains .exclude "a=1&b=2" none] "http://example.com/?a=1",
     viaBase [.list .include .hosts "example.com", .querycontains .exclude "a=1&b=2" none] "http://example.com/?a=1") =
    (true, false) := by
  decide +kernel

/-! ## Conformance (GROUP 4, Appendix A) -/

theorem conformance_checks :
    (xmlConformant ex21, xmlConformant [], xmlConformant [.list .include .hosts "a", .list .include .hosts "b"],
     xmlConformant [.list .include .pathcontains "a", .list .include .pathcontains "b"],
     xmlConformant [.foreign "shell:includepattern"]) = (true, false, false, true, false) := by
  decide +kernel

/-- Appendix A gives `excludepathcontains` "any number" (the footnote to Table 3 says only
`includepathcontains` may repeat); the translation follows Appendix A. -/
theorem exclude_pathcontains_repeatable :
    xmlConformant [.list .exclude .pathcontains "a", .list .exclude .pathcontains "b"] = true := by
  decide +kernel

/-- GROUP 2.2 "paths and query strings MUST NOT be included in the pattern". -/
theorem iripattern_no_path :
    (singleValueOk (.iripattern .include "example.com/foo"), singleValueOk (.iripattern .include "*.example.com")) =
    (false, true) := by
  decide +kernel

/-! ## 3.3 Extension example (ISAN) -/

/-- Example 3-4: in `^urn:isan:(1881-66C7-3420)|(1881-66C7-3421)` the alternation binds
loosest, so the second root is matched anywhere in any IRI. -/
theorem isan_precedence :
    (lenientEngine.matchesRe "^urn:isan:(1881-66C7-3420)|(1881-66C7-3421)" "http://evil.example/1881-66C7-3421",
     lenientEngine.matchesRe "^urn:isan:(1881-66C7-3420)|(1881-66C7-3421)" "urn:isan:1881-66C7-3420-0000-7-9F3A-0245-U") =
    (true, true) := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Powder.ExamplesGrouping
