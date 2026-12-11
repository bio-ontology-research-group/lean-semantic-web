import Owl2Verify.SemWeb.Full.WebAnnotation.Vocab
/-!
# Tables, algorithms and relations of the model that are not cardinality clauses

* Model 1.3.1 and Appendix A: the correspondence between media types and selector types, and what it
  obliges an implementation to do.
* Model 3.2.1, 3.2.3, 3.2.4, 3.2.5, 4.2.1, 4.2.4, 4.2.5, 4.3, 4.4, 3.2.7, 3.3.7, 5: the little
  algorithms and relations the text states (default processing language, fragment IRIs, string body
  rewriting, text selection, processing order, style class lookup, default choice, canonical IRI
  preservation, collection traversal).
* Vocabulary 4 (extension rule), Appendix B (frames).
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation

/-! ### Model 1.3.1 and Appendix A: media types and selectors -/

/-- The seven selector columns of the table of Appendix A. (`RangeSelector` and refinement have no column.) -/
inductive SelCol where
  | fragment | css | xpath | textQuote | textPosition | dataPosition | svg
  deriving DecidableEq, Repr

/-- Entry of the table: ✔︎ (relevant), ✘ (not relevant), ? (cannot be said in general). -/
inductive Rel where
  | yes | no | maybe
  deriving DecidableEq, Repr

open Rel in
/-- Appendix A, the table. Columns in the order of `SelCol`. -/
def tableA : List (String × List Rel) := [
  ("HTML (text/html)", [yes, yes, yes, yes, yes, no, no]),
  ("CSV (text/csv)", [yes, no, no, yes, yes, no, no]),
  ("Plain Text (text/plain)", [yes, no, no, yes, yes, no, no]),
  ("Other text files (text/*)", [maybe, no, no, yes, yes, no, no]),
  ("EPUB2, EPUB3 (application/epub+zip)", [yes, no, no, yes, no, no, no]),
  ("PDF (application/pdf)", [yes, no, no, yes, yes, no, no]),
  ("XML (application/xml, application/*+xml)", [yes, yes, yes, yes, yes, no, no]),
  ("SVG (image/svg+xml)", [yes, yes, yes, yes, yes, no, yes]),
  ("Image, other than SVG", [yes, no, no, no, no, maybe, yes]),
  ("Video (video/*)", [yes, no, no, no, no, maybe, yes]),
  ("Binary Data Files", [maybe, no, no, no, no, yes, no])]

open Rel in
/-- Appendix A.1 (non-normative): further combinations (the daggers on TSV and Turtle are not recorded). -/
def tableA1 : List (String × List Rel) := [
  ("CSS (text/css)", [no, no, no, yes, yes, no, no]),
  ("TSV (text/tab-separated-values)", [yes, no, no, yes, yes, no, no]),
  ("RDF/Turtle (text/turtle)", [yes, no, no, maybe, maybe, no, no]),
  ("JSON (application/json, application/*+json)", [no, no, no, yes, maybe, no, no]),
  ("Programming languages", [no, no, no, yes, maybe, no, no])]

/-- Model 1.3.1: what an entry obliges. -/
inductive Obligation where
  | mustImplement  -- ✔︎: "A conforming implementation MUST implement that particular combination if it handles the corresponding media type"
  | shouldIgnore   -- ✘: "Conforming implementations SHOULD ignore that particular combination"
  | mayImplement   -- ?: "Conforming implementations MAY implement that particular combination"
  deriving DecidableEq, Repr

/-- The obligation of a table entry. -/
def Rel.obligation : Rel → Obligation
  | .yes => .mustImplement
  | .no => .shouldIgnore
  | .maybe => .mayImplement

/-- The selector columns, in table order. -/
def selCols : List SelCol := [.fragment, .css, .xpath, .textQuote, .textPosition, .dataPosition, .svg]

/-- Table lookup. -/
def tableEntry (t : List (String × List Rel)) (media : String) (c : SelCol) : Option Rel :=
  (t.find? (fun r => r.1 == media)).bind (fun r =>
    (selCols.zip r.2).find? (fun p => p.1 == c) |>.map (·.2))

/-- An implementation (set of implemented combinations) conforms in the sense of 1.3.1 for the media
types it handles: every ✔︎ combination of a handled media type is implemented. -/
def conformsToTable (impl : List (String × SelCol)) (handled : List String) : Bool :=
  handled.all (fun m => selCols.all (fun c =>
    match tableEntry tableA m c with
    | some .yes => impl.contains (m, c)
    | _ => true))

/-! ### Model 4.2.1: fragment specifications -/

/-- The table of fragment specifications: name, specification IRI, example fragment. -/
def fragmentSpecs : List (String × String × String) := [
  ("HTML", "http://tools.ietf.org/rfc/rfc3236", "namedSection"),
  ("PDF", "http://tools.ietf.org/rfc/rfc3778", "page=10&viewrect=50,50,640,480"),
  ("Plain Text", "http://tools.ietf.org/rfc/rfc5147", "char=0,10"),
  ("XML", "http://tools.ietf.org/rfc/rfc3023", "xpointer(/a/b/c)"),
  ("RDF/XML", "http://tools.ietf.org/rfc/rfc3870", "namedResource"),
  ("CSV", "http://tools.ietf.org/rfc/rfc7111", "row=5-7"),
  ("Media", "http://www.w3.org/TR/media-frags/", "xywh=50,50,640,480"),
  ("SVG", "http://www.w3.org/TR/SVG/", "svgView(viewBox(50,50,640,480))"),
  ("EPUB3", "http://www.idpf.org/epub/linking/cfi/epub-cfi.html", "epubcfi(/6/4[chap01ref]!/4[body01]/10[para05]/3:10)")]

/-- Model 4.2.1 Note: "The IRI that uses the fragment may be reconstructed by concatenating the
source, a #, and the value." -/
def fragmentIri (source value : String) : String := source ++ "#" ++ value

/-- Split an IRI at its first `#` (Model 3.2.3: "IRIs with a fragment component"). -/
def splitFragment (s : String) : String × Option String :=
  let cs := s.toList
  let pre := cs.takeWhile (· != '#')
  let rest := cs.dropWhile (· != '#')
  (String.ofList pre, match rest with | _ :: r => some (String.ofList r) | [] => none)

/-! ### Model 1.4: values of properties and relationships, read literally -/

/-- Model 1.4, Relationship: "The valid values for a Relationship are: a quoted string containing an
IRI, an object that has the "id" property, or an array containing either of these if more than one
is allowed." Read literally. (Examples such as Example 5, whose body is an object without `id`, are not
valid under this reading: Observation.) -/
def relationshipValueLiteral : Json → Bool
  | .str _ => true
  | .obj kvs => kvs.any (fun kv => kv.1 == "id")
  | .arr xs => xs.all (fun x => match x with
      | .str _ => true
      | .obj kvs => kvs.any (fun kv => kv.1 == "id")
      | _ => false)
  | _ => false

/-- Model 1.4, Property: "any data type other than object, or an array containing members of that
data type". -/
def propertyValueLiteral : Json → Bool
  | .obj _ => false
  | .arr xs => xs.all (fun x => match x with | .obj _ => false | .arr _ => false | _ => true)
  | _ => true

/-! ### Model 3.2.1 and 3.2.4: defaults -/

/-- Model 3.2.1 `processingLanguage`: "If this property is not present and the language property is
present with a single value, then the client SHOULD use that language for processing requirements." -/
def effectiveProcessingLanguage (processing : List String) (language : List String) : Option String :=
  match processing, language with
  | p :: _, _ => some p
  | [], [l] => some l
  | _, _ => none

/-- Model 3.2.4: "Systems SHOULD assume that Textual Bodies have the Text class". -/
def effectiveTypes (ts : List String) : List String :=
  if ts.contains cTextualBody && !ts.contains "http://purl.org/dc/dcmitype/Text"
  then ts ++ ["http://purl.org/dc/dcmitype/Text"] else ts

/-! ### Model 3.2.5: string body -/

/-- Model 3.2.5: the string body "MUST be interpreted as if it were the value of the value property of
a Textual Body" with `format` `text/plain`: the equivalent Textual Body construction. -/
def bodyValueToTextualBody (a : Json) : Json :=
  match a with
  | .obj kvs =>
    .obj (kvs.flatMap (fun kv =>
      if kv.1 == "bodyValue" then
        [("body", .obj [("type", .str "TextualBody"), ("value", kv.2), ("format", .str "text/plain")])]
      else [kv]))
  | j => j

/-! ### Model 3.2.7: choice -/

/-- Model 3.2.7 and Vocabulary 2.1.2: "If the consuming application cannot determine the user's
preference, then it should use the first in the list": the default choice. -/
def chooseDefault {α : Type} : List α → Option α
  | [] => none
  | x :: _ => some x

/-- A consuming application's choice among alternatives: first item satisfying the preference, else
the first in the list. -/
def choose {α : Type} (pref : α → Bool) (items : List α) : Option α :=
  match items.find? pref with
  | some x => some x
  | none => chooseDefault items

/-! ### Model 3.3.7: canonical IRI -/

/-- Model 3.3.7: "If this property is set, then systems MUST NOT change or delete it." A transition
from an annotation's canonical IRIs `old` to those of its next version `new` is allowed when every old
canonical IRI is kept. -/
def canonicalPreserved (old new : List String) : Bool := old.all (fun c => new.contains c)

/-! ### Model 4.2.4 to 4.2.8: what selectors select (text as a list of code points) -/

/-- Text Position Selector (4.2.5): positions count code points from 0; the start is included, the
end is not. "if the document was 'abcdefghijklmnopqrstuvwxyz', the start was 4, and the end was 7,
then the selection would be 'efg'". -/
def textPositionSelect (doc : List Char) (start stop : Nat) : List Char := (doc.drop start).take (stop - start)

/-- Data Position Selector (4.2.6): the same on bytes. -/
def dataPositionSelect (data : List Nat) (start stop : Nat) : List Nat := (data.drop start).take (stop - start)

/-- Text Quote Selector (4.2.4): the start positions at which `prefix ++ exact ++ suffix` occurs in the
document (prefix and suffix optional, as they are SHOULD). "If ... multiple matching text sequences,
then the selection SHOULD be treated as matching all of the matches." -/
def textQuoteMatches (doc : List Char) (exact : List Char) (pre suf : List Char) : List Nat :=
  (List.range (doc.length + 1)).filter (fun i =>
    i ≥ pre.length &&
    (doc.drop (i - pre.length)).take pre.length == pre &&
    (doc.drop i).take exact.length == exact &&
    (doc.drop (i + exact.length)).take suf.length == suf)

/-- The text a Text Quote Selector selects, for each match. -/
def textQuoteSelect (doc exact pre suf : List Char) : List (List Char) :=
  (textQuoteMatches doc exact pre suf).map (fun _ => exact)

/-- Range Selector (4.2.8), on text positions: "everything from the beginning of the starting selector
through to the beginning of the ending selector, but not including it". `s` and `e` are the start
positions of the matches of the start and end selectors. -/
def rangeSelect (doc : List Char) (s e : Nat) : List Char := textPositionSelect doc s e

/-! ### Model 4.3: states are processed before selectors and styles -/

/-- Processing stages of a Specific Resource (Model 4.3: "States MUST be processed before processing
Selector or Style information"). -/
inductive Stage where
  | state | selector | style
  deriving DecidableEq, Repr

/-- The order of processing. -/
def processingOrder : List Stage := [.state, .selector, .style]

/-- Position of a stage in the processing order. -/
def Stage.pos (s : Stage) : Nat :=
  match s with | .state => 0 | .selector => 1 | .style => 2

/-! ### Model 4.4: style classes -/

/-- Model 4.4: "If a Specific Resource has a styleClass value, but no such class is described by a
stylesheet attached to the Annotation, then the styleClass MUST be ignored." `described` are the
class names the stylesheet defines (a parameter: CSS is not parsed here). -/
def effectiveStyleClasses (described : List String) (styleClasses : List String) : List String :=
  styleClasses.filter (fun c => described.contains c)

/-! ### Model 5: traversing a collection -/

/-- A page of the store as seen by a client: its annotations and the IRI of the next page. -/
structure PageData where
  items : List String
  next : Option String

/-- Dereferencing pages is a parameter: a store from IRI to page. -/
abbrev PageStore := String → Option PageData

/-- Model 5.1: "By starting with the first Annotation in the first Page, and traversing the Pages to the
last Annotation of the last Page, all Annotations in the Collection will have been discovered."
Follows `next` links from `first`, at most `fuel` pages (modelling note). -/
def traverse (store : PageStore) : Nat → Option String → List String
  | 0, _ => []
  | _, none => []
  | f + 1, some p =>
    match store p with
    | none => []
    | some d => d.items ++ traverse store f d.next

/-! ### Vocabulary 4: extensions -/

/-- Vocabulary 4: "Extension contexts MUST NOT redefine existing JSON-LD keys from the Web Annotation
context." -/
def extensionContextOk (ext : List CtxEntry) : Bool :=
  ext.all (fun e => (ctxLookup e.term).isNone)

/-- Vocabulary 4: "Implementations MUST ignore unfamiliar properties when processing the data": the
keys of an object that the conversion drops (neither a keyword nor a term or compact IRI of the context). -/
def droppedKeys (j : Json) : List String :=
  j.keys.filter (fun k => !(k == "@context" || k == "id" || k == "type" || (keyPred k).isSome))

/-! ### Vocabulary Appendix B: JSON-LD frames (non-normative) -/

/-- B.1: the annotation frame: JSON key and whether it is embedded (`@embed`). -/
def annotationFrame : List (String × Bool) := [
  ("via", false), ("canonical", false), ("rights", false), ("motivation", false),
  ("body", true), ("target", true), ("creator", true), ("generator", true), ("audience", true)]

/-- B.2: the collection frame. -/
def collectionFrame : List (String × Bool) := [("first", false), ("last", false)]

/-- B.3: the page frame. -/
def pageFrame : List (String × Bool) := [
  ("next", false), ("prev", false), ("partOf", false), ("items", true)]

/-- Every key of a frame is a term of the context. -/
def frameKeysInContext (f : List (String × Bool)) : Bool := f.all (fun p => (ctxLookup p.1).isSome)

end Owl2Verify.SemWeb.Full.WebAnnotation
