/-
Microdata to RDF - Second Edition (W3C Interest Group Note 16 December 2014),
https://www.w3.org/TR/microdata-rdf/ : Lean translation (secondary document of this module).

Sections: 2 (attributes), 3 (vocabulary registry, property URI generation, value typing), 4
(vocabulary expansion), 5 (processor control), 6 (algorithm terms, the RDF conversion
algorithm, "generate the triples", "generate predicate URI"), Appendix A (`itemprop-reverse`),
Appendix D (default registry).

The item model of HTML Microdata (W3C Note 29 October 2013) that §6 relies on ("the properties
of an item", `element.itemValue`, top-level items) is transcribed here as well, because the
conversion cannot run without it. Elements are addressed by their path from the root (the list
of child indices); tree order is the lexicographic order of paths.
-/
import Owl2Verify.SemWeb.Full.HtmlRdfa.Base

namespace Owl2Verify.SemWeb.Full.HtmlRdfa.Microdata

open Owl2Verify.SemWeb.Full.HtmlRdfa

/-! ## The DOM addressed by paths -/

abbrev Path := List Nat

def nodeChildren : Node → List Node
  | .element _ _ cs => cs
  | .text _ => []

def nodeAttrs : Node → Attrs
  | .element _ as _ => as
  | .text _ => []

def nodeName : Node → Str
  | .element n _ _ => n
  | .text _ => []

def nodeIsElement : Node → Bool
  | .element _ _ _ => true
  | .text _ => false

/-- The node at a path. -/
def nodeAt : Node → Path → Option Node
  | n, [] => some n
  | .element _ _ cs, i :: p => match cs[i]? with | some c => nodeAt c p | none => none
  | .text _, _ :: _ => none

mutual
/-- All element paths of a subtree, in tree order (pre-order), prefixed by `pre`. -/
def elementPaths (pre : Path) : Node → List Path
  | .text _ => []
  | .element _ _ cs => pre :: elementPathsList pre 0 cs
def elementPathsList (pre : Path) (i : Nat) : List Node → List Path
  | [] => []
  | c :: cs => elementPaths (pre ++ [i]) c ++ elementPathsList pre (i + 1) cs
end

/-- Child element paths of the element at `p`. -/
def childElementPaths (root : Node) (p : Path) : List Path :=
  match nodeAt root p with
  | some n => ((List.range (nodeChildren n).length).zip (nodeChildren n)).filterMap
      (fun (i, c) => if nodeIsElement c then some (p ++ [i]) else none)
  | none => []

def attrsAt (root : Node) (p : Path) : Attrs := match nodeAt root p with | some n => nodeAttrs n | none => []
def nameAt (root : Node) (p : Path) : Str := match nodeAt root p with | some n => nodeName n | none => []
def hasAttr (root : Node) (p : Path) (a : Str) : Bool := (attrsAt root p).has a
def attrAt (root : Node) (p : Path) (a : Str) : Option Str := (attrsAt root p).get? a

/-- Tree order: lexicographic order of paths. -/
def pathLt : Path → Path → Bool
  | [], _ :: _ => true
  | _, [] => false
  | a :: p, b :: q => a < b || (a == b && pathLt p q)

def insertPath (x : Path) : List Path → List Path
  | [] => [x]
  | y :: ys => if pathLt x y then x :: y :: ys else y :: insertPath x ys

def sortPaths (l : List Path) : List Path := l.foldr insertPath []

/-! ## §2 Attributes (from HTML Microdata) -/

def aItemscope : Str := hs% "itemscope"
def aItemtype : Str := hs% "itemtype"
def aItemprop : Str := hs% "itemprop"
def aItemid : Str := hs% "itemid"
def aItemref : Str := hs% "itemref"
/-- Appendix A: "itemprop-reverse". -/
def aItempropReverse : Str := hs% "itemprop-reverse"

/-- "item: An item is described by an element containing an itemscope attribute." -/
def isItem (root : Node) (p : Path) : Bool := hasAttr root p aItemscope

/-- `itemtype`: "one or more types of an item"; `element.itemType` is the token list. -/
def itemTypes (root : Node) (p : Path) : List Str := tokens ((attrAt root p aItemtype).getD [])

/-- "property names: The tokens of an element's itemprop attribute." -/
def propertyNames (attr : Str) (root : Node) (p : Path) : List Str := tokens ((attrAt root p attr).getD [])

/-- "top-level item: An item which does not contain an itemprop attribute", in tree order
(`document.getItems`). -/
def topLevelItems (root : Node) : List Path :=
  (elementPaths [] root).filter (fun p => isItem root p && !hasAttr root p aItemprop)

/-- The first element with the given `id`, in tree order. -/
def findById (root : Node) (id : Str) : Option Path :=
  (elementPaths [] root).find? (fun p => attrAt root p (hs% "id") == some id)

/-! ## The properties of an item (HTML Microdata, "the properties of an item"; §6.1 "item
properties")

1. Let results, memory, pending be empty. 2. Add root to memory. 3. Add the child elements of
root to pending. 4. If root has an itemref attribute, for each token ID, if there is an element
in the home subtree of root with the ID ID, add the first such element to pending. 5-11. Loop:
remove an element from pending as current; if current is already in memory, skip it (a
microdata error); add current to memory; if current does not have an itemscope attribute, add
its child elements to pending; if current has the property attribute with one or more names,
add current to results. 12. Sort results in tree order.

The attribute is `itemprop` for the properties and `itemprop-reverse` for the reverse properties
(Appendix A.1). -/
def crawl (root : Node) (attr : Str) : Nat → List Path → List Path → List Path → List Path
  | 0, _, _, results => results
  | _ + 1, _, [], results => results
  | fuel + 1, memory, cur :: pending, results =>
    if memory.contains cur then crawl root attr fuel memory pending results
    else
      let pending := if isItem root cur then pending else pending ++ childElementPaths root cur
      let results := if (propertyNames attr root cur).isEmpty then results else results ++ [cur]
      crawl root attr fuel (cur :: memory) pending results

/-- Fuel for `crawl`: every element is taken out of `pending` unskipped at most once and adds
its children once, so pushes are bounded by twice the number of elements plus the `itemref`
tokens. (Argued, not proved.) -/
def crawlFuel (root : Node) (p : Path) : Nat :=
  2 * (elementPaths [] root).length + (tokens ((attrAt root p aItemref).getD [])).length + 1

def propertiesOf (attr : Str) (root : Node) (item : Path) : List Path :=
  let refs := (tokens ((attrAt root item aItemref).getD [])).filterMap (findById root)
  sortPaths (crawl root attr (crawlFuel root item) [item] (childElementPaths root item ++ refs) [])

/-- §6.1 "item properties" (`element.properties`). -/
def itemProperties (root : Node) (item : Path) : List Path := propertiesOf aItemprop root item

/-- Appendix A.1 "reverse properties". -/
def reverseProperties (root : Node) (item : Path) : List Path := propertiesOf aItempropReverse root item

/-! ## Language of a node and the element value -/

/-- The language of the element at a path (HTML5: nearest `xml:lang`/`lang` on an
ancestor-or-self, else the document's default). -/
def languageAt (dflt : Option Str) : Node → Path → Option Str
  | .element _ as cs, p =>
    let l := enterLanguage dflt as
    match p with
    | [] => l
    | i :: q => match cs[i]? with | some c => languageAt l c q | none => l
  | .text _, _ => dflt

/-- §6.1: "URL property element (a, area, audio, embed, iframe, img, link, object, source,
track or video)". -/
def urlPropertyElements : List Str :=
  [hs% "a", hs% "area", hs% "audio", hs% "embed", hs% "iframe", hs% "img", hs% "link",
   hs% "object", hs% "source", hs% "track", hs% "video"]

/-- HTML Microdata `itemValue` for a URL property element: the attribute that holds the URL
(`href` for a, area, link; `data` for object; `src` otherwise). -/
def urlAttribute (name : Str) : Str :=
  if name == hs% "a" || name == hs% "area" || name == hs% "link" then hs% "href"
  else if name == hs% "object" then hs% "data" else hs% "src"

/-! ### HTML5 microsyntaxes intersected with the XSD lexical forms (§6.1 "property value")

"If the value is a valid date string having the lexical form of xsd:date" and so on: both the
HTML5 microsyntax and the XSD lexical form must match. The HTML5 microsyntaxes are approximated
by the restrictions they add to the XSD forms: no time zone on dates, months, years and times; no
leading `-`; durations without years and months and without sign. -/

def startsDigit (s : Str) : Bool := match s with | c :: _ => isDigitC c | [] => false

/-- No time zone designator after the date or time: the string ends in a digit. -/
def endsDigit (s : Str) : Bool := match s.getLast? with | some c => isDigitC c | none => false

def mdDate (s : Str) : Bool := startsDigit s && isDate s && dateFrag s == some []
def mdTime (s : Str) : Bool := startsDigit s && isTime s && endsDigit s
def mdDateTime (s : Str) : Bool := startsDigit s && isDateTime s
def mdGYearMonth (s : Str) : Bool := startsDigit s && isGYearMonth s && endsDigit s
/-- "a valid non-negative integer having the lexical form of xsd:gYear". -/
def mdGYear (s : Str) : Bool := !s.isEmpty && s.all isDigitC && isGYear s
/-- HTML5 valid duration strings have no year or month components. -/
def mdDuration (s : Str) : Bool :=
  isDuration s && s.head? == some 'P' && !s.contains 'Y' &&
    !((s.takeWhile (· != 'T')).contains 'M')

/-- HTML5 "valid integer" (`-?[0-9]+`) with the xsd:integer form. -/
def mdInteger (s : Str) : Bool := isInteger s && s.head? != some '+'
/-- HTML5 "valid floating-point number" with the xsd:double form (no `+`, `INF`, `NaN`, and a
digit before any `.`). -/
def mdDouble (s : Str) : Bool :=
  let m := match s with | '-' :: r => r | r => r
  isDouble s && startsDigit m && !s.contains 'I' && !s.contains 'N'

/-- What Microdata to RDF takes from HTML5 and the URL Standard: "absolute URL" (§6.1, "defined in
[HTML5]"), the "canonicalized fragment" ("defined in [URL]"), the HTML5 microsyntaxes of the
`meter`, `data` and `time` values ("a valid integer", "a valid floating-point number", "a valid date
string", ...), and the document base ("defined in [HTML5]"). -/
structure Html5Syntax where
  /-- "absolute URL" -/
  absoluteUrl : Str → Bool
  /-- "canonicalized fragment" of a name -/
  canonicalFragment : Str → Str
  /-- "a valid integer" with "the lexical form of xsd:integer" -/
  validInteger : Str → Bool
  /-- "a valid floating-point number" with "the lexical form of xsd:double" -/
  validFloat : Str → Bool
  validDate : Str → Bool
  validTime : Str → Bool
  validDateTime : Str → Bool
  validMonth : Str → Bool
  validYear : Str → Bool
  validDuration : Str → Bool
  /-- "document base" of a document; `none` uses the first `base` element and the environment's
  resolver. -/
  documentBaseUrl : Option (Document → IRI)

/-- The value of a property: an item (to be converted) or an RDF term. -/
inductive PValue where
  | item (p : Path)
  | term (t : Term)
  deriving DecidableEq, Repr

def langLit (lang : Option Str) (v : Str) : Term :=
  match lang with
  | some l => if l.isEmpty then .lit (.plain v none) else .lit (.plain v (some l))
  | none => .lit (.plain v none)

def typedLit (v : Str) (t : String) : Term := .lit (.typed v (xsdName t.toList))

/-- §6.1 "property value", case by case. -/
def propertyValue (H : Html5Syntax) (resolve : IRI → Str → IRI) (base : IRI) (dfltLang : Option Str)
    (root : Node) (p : Path) : PValue :=
  let name := nameAt root p
  let lang := languageAt dfltLang root p
  let text := match nodeAt root p with | some n => Node.textContent n | none => []
  if isItem root p then .item p
  else if urlPropertyElements.contains name then
    .term (.res (.iri (match attrAt root p (urlAttribute name) with
      | some v => resolve base v
      | none => [])))
  else if name == hs% "meter" || name == hs% "data" then
    let v := (attrAt root p (hs% "value")).getD []
    .term (if H.validInteger v then typedLit v "integer" else if H.validFloat v then typedLit v "double"
      else .lit (.plain v none))
  else if name == hs% "meta" && hasAttr root p (hs% "content") then
    .term (langLit lang ((attrAt root p (hs% "content")).getD []))
  else if name == hs% "time" then
    let v := match attrAt root p (hs% "datetime") with | some d => d | none => text
    .term (if H.validDate v then typedLit v "date"
      else if H.validTime v then typedLit v "time"
      else if H.validDateTime v then typedLit v "dateTime"
      else if H.validMonth v then typedLit v "gYearMonth"
      else if H.validYear v then typedLit v "gYear"
      else if H.validDuration v then typedLit v "duration"
      else langLit lang v)
  else .term (langLit lang text)

/-! ## §3 Vocabulary registry -/

/-- A property entry: "a property definition may have either equivalentProperty or
subPropertyOf keys having a IRI value (or array of IRI values)". -/
structure PropRule where
  subPropertyOf : List IRI := []
  equivalentProperty : List IRI := []
  deriving DecidableEq, Repr

/-- "The registry associates a URI prefix with one or more key-value pairs"; the only key the
Second Edition keeps is `properties`. -/
structure VocabEntry where
  uriPrefix : IRI
  properties : List (Str × PropRule) := []
  deriving DecidableEq, Repr

abbrev Registry := List VocabEntry

/-- Appendix D, "the default registry in JSON format, as of the time of publication" (identical to
the document served at http://www.w3.org/ns/md, fetched December 2026). -/
def defaultRegistry : Registry :=
  [{ uriPrefix := hs% "http://schema.org/",
     properties := [(hs% "additionalType", { subPropertyOf := [rdfType] })] },
   { uriPrefix := hs% "http://microformats.org/profile/hcard" }]

/-- §6.1 "vocabulary": "A vocabulary URI is not allowed to be a prefix of another vocabulary
URI." -/
def Registry.noPrefixOverlap (r : Registry) : Bool :=
  r.all (fun a => r.all (fun b => a.uriPrefix == b.uriPrefix || !a.uriPrefix.isPrefixOf b.uriPrefix))

/-- The vocabulary entry whose URI prefix starts the IRI (§6.3 step 6: "a character for
character match of type up to the length of the URI prefix"). -/
def Registry.matchPrefix (r : Registry) (t : IRI) : Option VocabEntry :=
  r.find? (fun e => e.uriPrefix.isPrefixOf t)

/-- §4 Note: "this specification requires that all values of a owl:equivalentProperty registry
entry have their own rules with those values as keys within the property section of their
respective vocabularies" (read: the entry whose prefix starts the value has a property named by
the rest of the value). -/
def Registry.equivalentsHaveRules (r : Registry) : Bool :=
  r.all (fun e => e.properties.all (fun (_, rule) => rule.equivalentProperty.all (fun v =>
    match r.matchPrefix v with
    | some e' => e'.properties.any (fun kv => e'.uriPrefix ++ kv.1 == v)
    | none => false)))

def Registry.wf (r : Registry) : Bool := r.noPrefixOverlap && r.equivalentsHaveRules

/-- §6.3 step 9.6: the `subPropertyOf` and `equivalentProperty` values for `name` in the
vocabulary `vocab`. -/
def Registry.equivs (r : Registry) (vocab : Option IRI) (name : Str) : List IRI :=
  match vocab with
  | some v =>
    match r.find? (fun e => e.uriPrefix == v) with
    | some e => match e.properties.find? (fun kv => kv.1 == name) with
      | some (_, rule) => rule.subPropertyOf ++ rule.equivalentProperty
      | none => []
    | none => []
  | none => []

/-- §4: "Such an entry causes the processor to generate triples associating the source property
IRI with the target property IRI using either rdf:subPropertyOf or owl:equivalentProperty
predicates." Read literally this asks for schema-level triples; the algorithm of §6.3 instead
generates instance triples (step 9.6). Given here for the literal reading (`rdfs:subPropertyOf`;
the text writes `rdf:subPropertyOf`, which does not exist). -/
def Registry.relationTriples (r : Registry) : Graph :=
  r.flatMap (fun e => e.properties.flatMap (fun (n, rule) =>
    rule.subPropertyOf.map (fun t => (⟨.iri (e.uriPrefix ++ n), hs% "http://www.w3.org/2000/01/rdf-schema#subPropertyOf", .res (.iri t)⟩ : Triple)) ++
    rule.equivalentProperty.map (fun t => (⟨.iri (e.uriPrefix ++ n), hs% "http://www.w3.org/2002/07/owl#equivalentProperty", .res (.iri t)⟩ : Triple))))

/-! ## §6.1 evaluation context, §6.4 generate predicate URI -/

/-- §6.1 "evaluation context": "memory: a mapping of items to subjects" (kept in the state, shared
by all copies of the context: see the Observations), "current type", "current vocabulary". -/
structure EvalContext where
  currentType : Option IRI := none
  currentVocabulary : Option IRI := none

def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (0x30 + n) else Char.ofNat (0x41 + n - 10)

/-- §6.1 "canonicalized fragment": "Non-Unicode characters, and characters less than U+0020 SPACE
character (" ") are subject to percent escaping" (the URL Standard's fragment encoding is
delegated; only the characters the text names are escaped). -/
def canonFragment (s : Str) : Str :=
  s.flatMap (fun c => if c.toNat < 0x20 then ['%', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)] else [c])

/-- §6.4 Generate Predicate URI. -/
def generatePredicateURI (H : Html5Syntax) (base : IRI) (ctx : EvalContext) (name : Str) : IRI :=
  -- 1. "If name is an absolute URL, return name as a URI reference."
  if H.absoluteUrl name then name
  else match ctx.currentType with
    -- 2. "If current type from context is null ... Return the URI reference that is the document
    --    base with its fragment set to the canonicalized fragment value of name."
    | none => stripFragment base ++ ['#'] ++ H.canonicalFragment name
    | some _ =>
      -- 3. "Set expandedURI to the URI reference constructed by appending the canonicalized
      --    fragment value of name to current vocabulary, separated by a U+0023 NUMBER SIGN
      --    character ("#") unless the current vocabulary ends with either ... "#" or ... "/"."
      let v := ctx.currentVocabulary.getD []
      let sep := match v.getLast? with | some '#' => [] | some '/' => [] | _ => ['#']
      -- 4. "Return expandedURI."
      v ++ sep ++ H.canonicalFragment name

/-- §6.3 step 7, as written: "construct vocab by removing everything following the last SOLIDUS
U+002F ("/") or NUMBER SIGN U+0023 ("#") from the path component of type" (the fragment is not
part of the path component). -/
def vocabFromPathLiteral (t : IRI) : IRI :=
  let noFrag := stripFragment t
  let noQuery := noFrag.takeWhile (· != '?')
  let r := (noQuery.reverse.dropWhile (fun c => c != '/' && c != '#')).reverse
  if r.length ≤ (schemeAuthority t).length then schemeAuthority t ++ ['/'] else r

/-- §3.1: "The vocabulary URI prefix is made from the first itemtype value by stripping either the
fragment content or last path segment, if the value has no fragment". The model's reading of
step 7 (see the Observations). -/
def vocabFromType (t : IRI) : IRI :=
  if t.contains '#' then stripFragment t ++ ['#'] else vocabFromPathLiteral t

/-! ## §6.2, §6.3 and A.2: the conversion -/

/-- The stand-ins used for the examples: the scheme test for absolute URLs, the percent escaping of
the characters the text names, and the HTML5 microsyntaxes approximated by restrictions of the XSD
lexical forms (see the Observations). -/
def html5Default : Html5Syntax where
  absoluteUrl := isAbsIRI
  canonicalFragment := canonFragment
  validInteger := mdInteger
  validFloat := mdDouble
  validDate := mdDate
  validTime := mdTime
  validDateTime := mdDateTime
  validMonth := mdGYearMonth
  validYear := mdGYear
  validDuration := mdDuration
  documentBaseUrl := none

structure Env where
  registry : Registry := defaultRegistry
  resolve : IRI → Str → IRI := simpleResolve
  /-- §6.3 step 7: `vocabFromType` (§3.1 reading) or `vocabFromPathLiteral`. -/
  vocabOf : IRI → IRI := vocabFromType
  /-- Appendix A: whether `itemprop-reverse` is processed. -/
  reverse : Bool := true
  /-- The notions taken from HTML5 and the URL Standard. -/
  html5 : Html5Syntax := html5Default

/-- The state: "memory" (items to subjects), the blank-node counter, the triples. -/
structure MState where
  memory : List (Path × Resource) := []
  next : Nat := 0
  out : Graph := []

def MState.emit (st : MState) (t : Triple) : MState := { st with out := st.out ++ [t] }

/-- §6.3 "Generate the triples" for the item at `item`, given the evaluation context; returns the
subject. Items may refer to each other in cycles (through `itemref`), for which the algorithm as
written does not terminate; the recursion is cut by fuel (the number of elements of the document
bounds the nesting depth of a cycle-free structure). -/
def generateTriples (env : Env) (base : IRI) (dfltLang : Option Str) (root : Node) :
    Nat → EvalContext → Path → MState → Resource × MState
  | 0, _, item, st =>
    match st.memory.find? (fun e => e.1 == item) with
    | some e => (e.2, st)
    | none => (.bnode (.gen st.next), { st with next := st.next + 1 })
  | fuel + 1, ctx, item, st =>
    -- 1. subject: memory, else an absolute global identifier, else a new blank node
    let (subject, st) : Resource × MState :=
      match st.memory.find? (fun e => e.1 == item) with
      | some e => (e.2, st)
      | none =>
        match attrAt root item aItemid with
        | some id =>
          let g := env.resolve base id
          if env.html5.absoluteUrl g then (.iri g, st) else (.bnode (.gen st.next), { st with next := st.next + 1 })
        | none => (.bnode (.gen st.next), { st with next := st.next + 1 })
    -- 2. "Add a mapping from item to subject in memory"
    let st := if st.memory.any (fun e => e.1 == item) then st else { st with memory := st.memory ++ [(item, subject)] }
    -- 3. rdf:type for each absolute type
    let types := itemTypes root item
    let st := types.foldl (fun st t => if env.html5.absoluteUrl t then st.emit ⟨subject, rdfType, .res (.iri t)⟩ else st) st
    -- 4, 5. type: the first itemtype, otherwise the current type
    let type : Option IRI := match types.head? with | some t => some t | none => ctx.currentType
    -- 6, 7. vocab: a registry prefix, otherwise derived from type
    let vocab : Option IRI := match type with
      | some t => match env.registry.matchPrefix t with
        | some e => some e.uriPrefix
        | none => some (env.vocabOf t)
      | none => none
    -- 8. "Update evaluation context setting current vocabulary to vocab."
    let ctx : EvalContext := { ctx with currentVocabulary := vocab }
    -- 9. the properties
    let pctx : EvalContext := { ctx with currentType := type }
    let st := (itemProperties root item).foldl (fun st el =>
      (propertyNames aItemprop root el).foldl (fun st name =>
        let predicate := generatePredicateURI env.html5 base pctx name
        let (value, st) : Term × MState :=
          match propertyValue env.html5 env.resolve base dfltLang root el with
          | .item p => let (s, st) := generateTriples env base dfltLang root fuel pctx p st; (.res s, st)
          | .term t => (t, st)
        let st := st.emit ⟨subject, predicate, value⟩
        (env.registry.equivs vocab name).foldl (fun st eq => st.emit ⟨subject, eq, value⟩) st) st) st
    -- A.2 step 10: the reverse properties
    let st := if !env.reverse then st else
      (reverseProperties root item).foldl (fun st el =>
        (propertyNames aItempropReverse root el).foldl (fun st name =>
          let predicate := generatePredicateURI env.html5 base pctx name
          match propertyValue env.html5 env.resolve base dfltLang root el with
          | .item p =>
            let (s, st) := generateTriples env base dfltLang root fuel pctx p st
            st.emit ⟨s, predicate, .res subject⟩
          | .term (.res r) => st.emit ⟨r, predicate, .res subject⟩
          -- "it is an error for the value of itemprop-reverse to be a literal"
          | .term (.lit _) => st) st) st
    -- 10. "Return subject"
    (subject, st)

/-- §6.2 RDF Conversion Algorithm: "For each element that is also a top-level item, Generate the
triples for that item using the evaluation context." The document base is the address or the
`base` element (HTML5 "Resolving URLs"; the stand-in looks for the first `base` element). -/
def documentBase (env : Env) (d : Document) : IRI :=
  match env.html5.documentBaseUrl with
  | some f => f d
  | none =>
  match (elementPaths [] d.root).find? (fun p => nameAt d.root p == hs% "base" && hasAttr d.root p (hs% "href")) with
  | some p => env.resolve d.address ((attrAt d.root p (hs% "href")).getD [])
  | none => d.address

def toRdf (env : Env) (d : Document) : Graph :=
  let fuel := (elementPaths [] d.root).length + 1
  let base := documentBase env d
  let st := (topLevelItems d.root).foldl (fun st item =>
    (generateTriples env base d.transportLanguage d.root fuel {} item st).2) ({} : MState)
  dedupT st.out

/-- §5: "If specified, the registry must be loaded from the location indicated as the option
value, Otherwise, the processor MUST load the default registry from http://www.w3.org/ns/md."
Loading is a parameter (a registry already read). -/
def registryFor (option : Option Registry) : Registry := option.getD defaultRegistry

end Owl2Verify.SemWeb.Full.HtmlRdfa.Microdata
