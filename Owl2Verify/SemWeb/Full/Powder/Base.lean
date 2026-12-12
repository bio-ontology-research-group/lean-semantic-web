import Owl2Verify.SemWeb.Full.Powder.Document

/-!
# POWDER Formal Semantics: the transformation from POWDER to POWDER-BASE

Translation of FORMAL (<https://www.w3.org/TR/powder-formal/>, W3C Recommendation,
1 September 2009) sections 2.1, 4.1, 4.2 (with 4.2.1 and 4.2.2) and the POWDER-BASE part of
4.5, plus the matching GROUP tables (Table 4 and the templates of 2.1.2, 2.2, 2.5).

"The transform from POWDER to POWDER-BASE only affects elements related to IRI set definition,
taking tokens as input and yielding a set of regular expressions as output" (FORMAL 1).
-/

namespace Owl2Verify.SemWeb.Full.Powder

/-! ## FORMAL 4.1 White Space and List Pre-Processing -/

/-- FORMAL 4.1 step 3: "Escape all instances of the following characters within the string
using a \ character: . \ ? * + { } ( ) [ ] ! " # % & ' , - / : ; = > @ [ ] _ ` ~"
(the list is transcribed as printed, `[` and `]` appear twice). -/
def escapeList : List Char := ".\\?*+{}()[]!\"#%&',-/:;=>@[]_`~".toList

def escapeChars (cs : List Char) : List Char :=
  cs.flatMap fun c => if escapeList.contains c then ['\\', c] else [c]

/-- FORMAL 4.1 steps 1-4: collapse white space, replace each remaining space by `|` ("the
vertical bar character | (U+0124)" in the text; U+007C is used, see Observations), escape,
enclose in parentheses.  The result is the template variable `var`. -/
def listToRegex (s : String) : String :=
  let c1 := collapseWs s.toList
  let c2 := c1.map fun c => if c == ' ' then '|' else c
  let c3 := escapeChars c2
  String.ofList ('(' :: c3 ++ [')'])

/-- The value list after GROUP 2.1.5 data encoding (FORMAL 4.2: "the Grouping of Resources
document [GROUP] sets out a data processing and canonicalization process that must be
followed"), joined again with spaces, ready for `listToRegex`.  When no item needs encoding
this is `collapseWs` of the input. -/
def encodedList (cp : CanonParams) (k : ListKind) (v : String) : String :=
  " ".intercalate (encodedItems cp k v)

/-! ## FORMAL 4.2 Table 3 (= GROUP Table 4 and 2.5) -/

/-- The common prefix `\:\/\/(([^\/\?\#]*)\@)?` of the templates. -/
def tplAuth : String := "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?"

/-- FORMAL Table 3 "Template regular expressions for IRI constraints that take a white space
separated list of values", row by row. -/
def template : ListKind → String → String
  | .schemes, var => "^" ++ var ++ "\\:\\/\\/"
  | .hosts, var => tplAuth ++ "([^\\:\\/\\?\\#\\@]+\\.)?" ++ var ++ "(\\:([0-9]+))?\\/"
  | .ports, var => tplAuth ++ "([^\\:\\/\\?\\#\\@]+\\.)*[^\\:\\/\\?\\#\\@]+\\:" ++ var ++ "\\/"
  | .exactpaths, var => tplAuth ++ "([^\\:\\/\\?\\#\\@]*)(\\:([0-9]+))?" ++ var ++ "($|\\?|\\#)"
  | .pathcontains, var =>
    tplAuth ++ "([^\\:\\/\\?\\#\\@]*)(\\:([0-9]+))?\\/[^\\?\\#]*" ++ var ++ "[^\\?\\#]*[\\?\\#]?"
  | .pathstartswith, var => tplAuth ++ "([^\\:\\/\\?\\#\\@]*)(\\:([0-9]+))?" ++ var
  | .pathendswith, var =>
    tplAuth ++ "([^\\:\\/\\?\\#\\@]*)(\\:([0-9]+))?\\/[^\\?\\#]*" ++ var ++ "($|\\?|\\#)"
  | .resources, var => "^" ++ var ++ "$"

/-! ## FORMAL 4.2.1 Include/Exclude Query Contains -/

/-- FORMAL 4.2.1 template `\:\/\/(([^\/\?\#]*)\@)?([^\:\/\?\#\@]*)(\:([0-9]+))?\/[^\?\#]*\?([^\#]*d)?q(d|$)`
with `d` and `q` substituted as they are (the text does not ask for escaping). -/
def queryTemplate (d : Char) (q : List Char) : String :=
  tplAuth ++ "([^\\:\\/\\?\\#\\@]*)(\\:([0-9]+))?\\/[^\\?\\#]*\\?([^\\#]*" ++ String.ofList [d] ++
    ")?" ++ String.ofList q ++ "(" ++ String.ofList [d] ++ "|$)"

/-- FORMAL 4.2.1 "Split the supplied value at the delimiter, d, dropping that character in the
process; For each resulting sub string, q, create an includeregex or excluderegex". -/
def queryRegexes (value : String) (d : Option Char) : List String :=
  (splitAt (delimOf d) value.toList).map (queryTemplate (delimOf d))

/-! ## FORMAL 4.2.2 Include/Exclude IRI Pattern -/

/-- Result of matching an IRI pattern value against
`(([^:/\?\.]+):)?(//)?([^:/\?#@]+)(:([0-9]+))?`: `($2, $4, $6)`, empty strings for groups that
did not participate. -/
structure PatternGroups where
  s : String
  h : String
  p : String
  deriving Repr, DecidableEq

/-- Host part `[^:/\?#@]+` (greedy) followed by the optional port `(:([0-9]+))?`. -/
def patternRest (cs : List Char) : Option (String × String) :=
  let hostChars := cs.takeWhile fun c => !(c == ':' || c == '/' || c == '?' || c == '#' || c == '@')
  if hostChars.isEmpty then none
  else
    let rest := cs.drop hostChars.length
    let port :=
      match rest with
      | ':' :: r =>
        let ds := r.takeWhile isDigitChar
        if ds.isEmpty then "" else String.ofList ds
      | _ => ""
    some (String.ofList hostChars, port)

/-- FORMAL 4.2.2 step 1, computed directly from the regular expression's structure (leftmost
match at position 0, greedy groups, with backtracking over the optional scheme group). -/
def matchIriPatternRe (v : String) : Option PatternGroups :=
  let cs := v.toList
  let schemeChars := cs.takeWhile fun c => !(c == ':' || c == '/' || c == '?' || c == '.')
  let afterScheme : Option (List Char) :=
    if schemeChars.isEmpty then none
    else match cs.drop schemeChars.length with
      | ':' :: r => some r
      | _ => none
  let skipSlashes (r : List Char) : List Char :=
    match r with
    | '/' :: '/' :: r' => r'
    | _ => r
  let withScheme : Option PatternGroups :=
    afterScheme.bind fun r =>
      (patternRest (skipSlashes r)).map fun (h, p) => ⟨String.ofList schemeChars, h, p⟩
  match withScheme with
  | some g => some g
  | none => (patternRest (skipSlashes cs)).map fun (h, p) => ⟨"", h, p⟩

/-- FORMAL 4.2.2 steps 2-3: build `^s\:\/\/hp`. -/
def iriPatternRegex (v : String) : Option String :=
  (matchIriPatternRe v).map fun g =>
    let s := if g.s.isEmpty then "[A-Za-z]+" else g.s
    let p := if g.p.isEmpty then "(\\:[0-9]+)?" else "\\:" ++ g.p
    let h :=
      if g.h == "*" then "([^\\:\\/\\?\\#\\@]+\\.)*[^\\:\\/\\?\\#\\@]+"
      else match g.h.toList with
        | '*' :: '.' :: rest => "([^\\:\\/\\?\\#\\@]+\\.)+" ++ String.ofList rest
        | _ => "([^\\:\\/\\?\\#\\@]+\\.)*" ++ g.h
    "^" ++ s ++ "\\:\\/\\/" ++ h ++ p

/-! ## The transformation of an IRI set and of a document -/

/-- FORMAL 4.2: each POWDER IRI constraint becomes `includeregex`/`excluderegex` elements of
the same polarity.  Regular expressions are copied (GROUP 2.3 "copied verbatim").  An IRI
pattern that does not match the step-1 expression yields nothing (behaviour not defined). -/
def constraintToBase (cp : CanonParams) : IriConstraint → List IriConstraint
  | .list pol k v => [.regex pol (template k (listToRegex (encodedList cp k v)))]
  | .querycontains pol v d => (queryRegexes v d).map (.regex pol)
  | .iripattern pol v => ((iriPatternRegex v).map (.regex pol)).toList
  | .regex pol v => [.regex pol v]
  | .foreign n => [.foreign n]

def irisetToBase (cp : CanonParams) (s : IriSet) : IriSet := s.flatMap (constraintToBase cp)

def drToBase (cp : CanonParams) (r : DR) : DR := { r with irisets := r.irisets.map (irisetToBase cp) }

/-- FORMAL 2.1 / 4.5 "POWDER abouthosts elements are translated into POWDER-BASE aboutregex
elements ... using the same processing steps as for transforming includehosts". -/
def attrToBase (cp : CanonParams) : AttrItem → AttrItem
  | .abouthosts v => .aboutregex (template .hosts (listToRegex (encodedList cp .hosts v)))
  | a => a

def itemToBase (cp : CanonParams) : Item → Item
  | .dr r => .dr (drToBase cp r)
  | .ol rs => .ol (rs.map (drToBase cp))
  | i => i

/-- FORMAL 1 / 4.2 "Elements not concerned with IRI set definition are identical in POWDER and
POWDER-BASE." -/
def toBase (cp : CanonParams) (d : Doc) : Doc :=
  { d with attributions := d.attributions.map (·.map (attrToBase cp)),
           items := d.items.map (itemToBase cp) }

/-! ## Regular-expression meaning of a POWDER-BASE IRI set -/

/-- Membership of an IRI string in a POWDER-BASE IRI set: it matches every `includeregex` and
no `excluderegex` (GROUP 2.3, FORMAL 4.3 read operationally).  Non-regex constraints make the
test fail. -/
def baseTest (eng : RegexEngine) (u : String) : IriConstraint → Bool
  | .regex .include r => eng.matchesRe r u
  | .regex .exclude r => !eng.matchesRe r u
  | _ => false

def baseMember (eng : RegexEngine) (s : IriSet) (u : String) : Bool :=
  s.all (baseTest eng u)

/-- All regular expressions of a POWDER-BASE IRI set are well formed. -/
def baseWfC (eng : RegexEngine) : IriConstraint → Bool
  | .regex _ r => eng.wf r
  | _ => false

def baseWellFormed (eng : RegexEngine) (s : IriSet) : Bool :=
  s.all (baseWfC eng)

/-! ## A check on the regular-expression syntax of the templates -/

/-- Does the string use a backslash escape that is not an XSD `SingleCharEsc`, `\$` or a
supported multi-character escape?  (Purely syntactic scan; FORMAL 1.1 fixes the syntax to
XQuery 7.6.1.) -/
def hasNonXsdEscape : List Char → Bool
  | [] => false
  | '\\' :: c :: rest =>
    ((singleCharEsc c).isNone && !"dDsSwWiIcCpP".toList.contains c) || hasNonXsdEscape rest
  | _ :: rest => hasNonXsdEscape rest

end Owl2Verify.SemWeb.Full.Powder
