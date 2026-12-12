import Owl2Verify.SemWeb.Full.RdfXml.Examples

/-!
# RDF 1.1 XML Syntax: items added by the completion pass (December 2026)

Source: "RDF 1.1 XML Syntax", W3C Recommendation 25 February 2014,
<https://www.w3.org/TR/rdf-syntax-grammar/>.

* §6.1.7 the N-Triples production BLANK_NODE_LABEL (RDF 1.1 N-Triples, productions [141s],
  [157s], [158s], [160s]), transcribed because §6.1.7 delegates to it, and proofs that the label
  function of the model matches it and is injective ("MUST preserve distinct blank node
  identity");
* §5.1 the strict reading of "it is not permitted to use XML namespaces whose namespace name is
  the RDF namespace IRI concatenated with additional characters" (declarations and XML-literal
  content included), next to the lenient reading the grammar implements (observation
  RDFXML-12b);
* §5.2 the roles of the three kinds of RDF term (node / predicate), checked on outputs;
* §6.1.8, §6.1.9 and 7.2.11, 7.2.16, 7.2.17, 7.2.21 the "SHOULD be in Normal Form C"
  requirements, with NFC as a parameter (it needs the Unicode normalisation tables);
* the informative notes of §6.1.8 / §6.1.9 (literals beginning with a combining character are
  allowed; the whiteSpace facet has no effect on the mapping) as checks;
* §8: the recommended QName split for any "Letter or '_'" class, with XML 1.0's Letter
  (Appendix B, productions [84]–[86], transcribed) as the literal reading, and the
  implementation note on XSD lexical forms that need no white space processing.
-/

namespace Owl2Verify.SemWeb.Full.RdfXml

/-! ## §6.1.7 and N-Triples BLANK_NODE_LABEL

RDF 1.1 N-Triples:
```
[141s] BLANK_NODE_LABEL ::= '_:' (PN_CHARS_U | [0-9]) ((PN_CHARS | '.')* PN_CHARS)?
[157s] PN_CHARS_BASE ::= [A-Z] | [a-z] | [#x00C0-#x00D6] | [#x00D8-#x00F6] | [#x00F8-#x02FF]
       | [#x0370-#x037D] | [#x037F-#x1FFF] | [#x200C-#x200D] | [#x2070-#x218F]
       | [#x2C00-#x2FEF] | [#x3001-#xD7FF] | [#xF900-#xFDCF] | [#xFDF0-#xFFFD]
       | [#x10000-#xEFFFF]
[158s] PN_CHARS_U ::= PN_CHARS_BASE | '_' | ':'
[160s] PN_CHARS ::= PN_CHARS_U | '-' | [0-9] | #x00B7 | [#x0300-#x036F] | [#x203F-#x2040]
``` -/

/-- N-Triples [157s] PN_CHARS_BASE. -/
def isPNCharsBase (c : Char) : Bool :=
  let n := c.toNat
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') ||
  (0xC0 ≤ n && n ≤ 0xD6) || (0xD8 ≤ n && n ≤ 0xF6) || (0xF8 ≤ n && n ≤ 0x2FF) ||
  (0x370 ≤ n && n ≤ 0x37D) || (0x37F ≤ n && n ≤ 0x1FFF) || (0x200C ≤ n && n ≤ 0x200D) ||
  (0x2070 ≤ n && n ≤ 0x218F) || (0x2C00 ≤ n && n ≤ 0x2FEF) || (0x3001 ≤ n && n ≤ 0xD7FF) ||
  (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0xEFFFF)

/-- N-Triples [158s] PN_CHARS_U ::= PN_CHARS_BASE | '_' | ':'. -/
def isPNCharsU (c : Char) : Bool := isPNCharsBase c || c == '_' || c == ':'

/-- N-Triples [160s] PN_CHARS. -/
def isPNChars (c : Char) : Bool :=
  let n := c.toNat
  isPNCharsU c || c == '-' || isDigit c || n == 0xB7 ||
  (0x300 ≤ n && n ≤ 0x36F) || (0x203F ≤ n && n ≤ 0x2040)

/-- The part of [141s] after `_:`: `(PN_CHARS_U | [0-9]) ((PN_CHARS | '.')* PN_CHARS)?`. -/
def isBlankNodeLabelBody : List Char → Bool
  | [] => false
  | c :: rest =>
    (isPNCharsU c || isDigit c) &&
    (match rest.getLast? with
     | none => true
     | some l => rest.all (fun x => isPNChars x || x == '.') && isPNChars l)

/-- N-Triples [141s] BLANK_NODE_LABEL. -/
def isBlankNodeLabel (s : String) : Bool :=
  match s.toList with
  | '_' :: ':' :: body => isBlankNodeLabelBody body
  | _ => false

/-- Every NCName start character is a PN_CHARS_U. -/
theorem ncNameStart_pnCharsU (c : Char) (h : isNCNameStartChar c = true) :
    isPNCharsU c = true := by
  simp only [isNCNameStartChar, isPNCharsU, isPNCharsBase, Bool.or_eq_true] at h ⊢
  rcases h with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    simp [h]

/-- Every NCName character is a PN_CHARS or `.`. -/
theorem ncNameChar_pnChars (c : Char) (h : isNCNameChar c = true) :
    (isPNChars c || c == '.') = true := by
  simp only [isNCNameChar, Bool.or_eq_true] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h)
  · have := ncNameStart_pnCharsU c h; simp [isPNChars, this]
  all_goals simp [isPNChars, h]

/-- Characters of a named label. -/
theorem label_toList_named (s : String) :
    (BNodeId.named s).label.toList = 'n' :: s.toList ++ ['_'] := by
  simp [BNodeId.label]

/-- Named labels are injective. -/
theorem label_named_inj (s t : String) (h : (BNodeId.named s).label = (BNodeId.named t).label) :
    s = t := by
  have h2 := congrArg String.toList h
  rw [label_toList_named, label_toList_named] at h2
  simp at h2
  exact String.toList_inj.mp h2

/-- Generated labels are injective (`Nat.repr` is decoded by `Nat.ofDigitChars`). -/
theorem label_gen_inj (m n : Nat) (h : (BNodeId.gen m).label = (BNodeId.gen n).label) :
    m = n := by
  have h2 := congrArg String.toList h
  simp [BNodeId.label, Nat.toList_repr] at h2
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) h2
  simpa [Nat.ofDigitChars_ten_toDigits] using this

/-- §5.2 / §6.1.7: the label function is injective on all blank node identifiers. -/
theorem label_injective (a b : BNodeId) (h : a.label = b.label) : a = b := by
  cases a with
  | named s => cases b with
    | named t => rw [label_named_inj s t h]
    | gen n => exact absurd h (label_named_ne_gen s n)
  | gen m => cases b with
    | named t => exact absurd h.symm (label_named_ne_gen t m)
    | gen n => rw [label_gen_inj m n h]


/-- PN_CHARS_U ⊆ PN_CHARS. -/
theorem pnCharsU_pnChars (c : Char) (h : isPNCharsU c = true) : isPNChars c = true := by
  simp [isPNChars, h]

/-- Digits are PN_CHARS. -/
theorem digit_pnChars (c : Char) (h : isDigit c = true) : isPNChars c = true := by
  simp [isPNChars, h]

/-- NCName characters are allowed in the middle of a label. -/
theorem all_ncName_pn (cs : List Char) (h : cs.all isNCNameChar = true) :
    cs.all (fun x => isPNChars x || x == '.') = true := by
  simp only [List.all_eq_true] at h ⊢
  intro x hx
  exact ncNameChar_pnChars x (h x hx)

/-- Sufficient condition for [141s] after `_:`. -/
theorem body_of (a : Char) (rest : List Char) (ha : (isPNCharsU a || isDigit a) = true)
    (hall : rest.all (fun x => isPNChars x || x == '.') = true)
    (hlast : ∀ l, rest.getLast? = some l → isPNChars l = true) :
    isBlankNodeLabelBody (a :: rest) = true := by
  simp only [isBlankNodeLabelBody, ha, Bool.true_and]
  split
  · rfl
  · next l h => simp [hall, hlast l h]

/-- The label of an NCName `rdf:nodeID` value matches BLANK_NODE_LABEL. -/
theorem label_named_matches (s : String) (h : isNCName s = true) :
    isBlankNodeLabel ("_:" ++ (BNodeId.named s).label) = true := by
  unfold isNCName at h
  unfold isBlankNodeLabel
  rw [String.toList_append, label_toList_named]
  match hs : s.toList, h with
  | c :: cs, h =>
    simp only [Bool.and_eq_true] at h
    have h1 := pnCharsU_pnChars c (ncNameStart_pnCharsU c h.1)
    have h2 := all_ncName_pn cs h.2
    show isBlankNodeLabelBody ('n' :: ((c :: cs) ++ ['_'])) = true
    apply body_of
    · decide
    · have hu : isPNChars '_' = true := by decide
      simp [List.all_append, h1, h2, hu]
    · intro l hl
      rw [List.getLast?_concat] at hl
      cases hl
      decide

/-- The label of a generated identifier matches BLANK_NODE_LABEL. -/
theorem label_gen_matches (n : Nat) :
    isBlankNodeLabel ("_:" ++ (BNodeId.gen n).label) = true := by
  unfold isBlankNodeLabel
  have hd : ∀ x ∈ Nat.toDigits 10 n, isPNChars x = true := fun x hx =>
    digit_pnChars x (by
      have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hx
      simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
      simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨this.1, this.2⟩)
  rw [String.toList_append]
  simp only [BNodeId.label, String.toList_append, Nat.toList_repr]
  show isBlankNodeLabelBody ('g' :: Nat.toDigits 10 n) = true
  apply body_of
  · decide
  · simp only [List.all_eq_true]
    intro x hx
    simp [hd x hx]
  · intro l hl
    exact hd l (List.mem_of_getLast? hl)


/-- §6.1.7 for every blank node identifier the grammar can produce: identifiers taken from
`rdf:nodeID` are NCNames (production nodeIdAttr, checked by `checkNodeIdAttr`), generated
ones are numbers; in both cases the `string-value` "begins with "_:" and the entire value MUST
match the N-Triples BLANK_NODE_LABEL production". -/
theorem bnode_stringValue_matches (b : BNodeId)
    (h : ∀ s, b = .named s → isNCName s = true) :
    isBlankNodeLabel (Term.bnode b).stringValue = true := by
  cases b with
  | named s => exact label_named_matches s (h s rfl)
  | gen n => exact label_gen_matches n

/-- §6.1.7 "The function MUST preserve distinct blank node identity": the `string-value` of
blank node identifier events is injective. -/
theorem bnode_stringValue_injective (a b : BNodeId)
    (h : (Term.bnode a).stringValue = (Term.bnode b).stringValue) : a = b := by
  have h2 := congrArg String.toList h
  simp only [Term.stringValue, String.toList_append] at h2
  have h3 : a.label.toList = b.label.toList := List.append_cancel_left h2
  exact label_injective a b (String.toList_inj.mp h3)

/-- BLANK_NODE_LABEL on sample values: the identity function would fail on the NCName `a.`
(observation RDFXML-13), the model's label does not. -/
theorem blank_node_label_examples :
    isBlankNodeLabel "_:a." = false ∧ isBlankNodeLabel "_:a.b" = true ∧
    isBlankNodeLabel "_:1" = true ∧ isBlankNodeLabel "_:" = false ∧
    isBlankNodeLabel "_:-a" = false ∧
    isBlankNodeLabel (Term.bnode (.named "a.")).stringValue = true ∧
    (Term.bnode (.named "a.")).stringValue = "_:na._" := by
  decide

/-! ## §5.1, strict reading: no use of an extended RDF namespace anywhere in the document -/

mutual
/-- An element uses, declares, or has an attribute in, a namespace whose name is the RDF
namespace IRI with additional characters (§5.1), anywhere in its subtree, XML-literal content
included. -/
def Item.usesForbiddenNamespace : Item → Bool
  | .element _ _ n ds as _ cs =>
    n.any isForbiddenNamespace || ds.any (fun d => isForbiddenNamespace d.2) ||
    as.any (fun a => a.namespaceName.any isForbiddenNamespace) || Items.usesForbiddenNamespace cs
  | _ => false
/-- List version of `Item.usesForbiddenNamespace`. -/
def Items.usesForbiddenNamespace : List Item → Bool
  | [] => false
  | i :: is => Item.usesForbiddenNamespace i || Items.usesForbiddenNamespace is
end

/-- §5.1, strict reading over a whole document. -/
def DocumentII.usesForbiddenNamespace (d : DocumentII) : Bool :=
  Items.usesForbiddenNamespace d.children

/-- The transformation under the strict reading of §5.1: a document that declares or uses an
extended RDF namespace anywhere is rejected; otherwise as `parse`. -/
def parseStrict (P : Params Item) (d : DocumentII) : Except Err Output :=
  if d.usesForbiddenNamespace then .error (.forbiddenNamespace "declared or used") else parse P d

/-- §5.5 conformance under the strict reading of §5.1. -/
def IsConformingStrict (P : Params Item) (d : DocumentII) : Prop :=
  IsConforming P d ∧ d.usesForbiddenNamespace = false

/-- The two readings of §5.1 (observation RDFXML-12b): a declaration that is never used, and a
use inside XML-literal content, are accepted by the grammar's reading and rejected by the
strict one; a use in an element name is rejected by both. -/
theorem forbidden_namespace_readings :
    let declOnly := mkDoc "http://example.org/d" [
      nsEd "rdf" rdfNS "RDF" [(some "rdf", rdfNS), (some "bad", rdfNS ++ "more")] [] (ind [
        rE "Description" [rA "about" "http://example.org/x", egA "p" "v"] []])]
    let inLiteral := mkDoc "http://example.org/d" [
      rE "RDF" [] (ind [
        rE "Description" [rA "about" "http://example.org/x"] (ind [
          egE "p" [rA "parseType" "Literal"] [nsE "bad" (rdfNS ++ "more") "q" [] []]])])]
    let used := mkDoc "http://example.org/d" [
      rE "RDF" [] (ind [
        rE "Description" [rA "about" "http://example.org/x"] (ind [
          nsE "bad" (rdfNS ++ "more") "p" [] [tx "v"]])])]
    (match parse testParams declOnly with | .ok _ => true | .error _ => false) = true ∧
    (match parseStrict testParams declOnly with | .ok _ => false | .error _ => true) = true ∧
    (match parse testParams inLiteral with | .ok _ => true | .error _ => false) = true ∧
    (match parseStrict testParams inLiteral with | .ok _ => false | .error _ => true) = true ∧
    (match parse testParams used with | .ok _ => false | .error _ => true) = true ∧
    (match parseStrict testParams used with | .ok _ => false | .error _ => true) = true := by
  decide +kernel

/-! ## §5.2 roles of the terms -/

/-- §5.2 "Literals can only act as object nodes"; "Blank nodes can act as subject node and as
object node"; predicates are IRIs by construction (`Triple.p : String`): every triple of a
graph has an IRI or blank node subject. -/
def subjectsWellFormed (g : List Triple) : Bool := g.all (·.s.isSubjectTerm)

/-- Output graph of a document (empty on error). -/
def graphOrEmpty (d : DocumentII) : List Triple :=
  match parse testParams d with
  | .ok o => o.triples
  | .error _ => []

/-- §5.2 on the outputs of the examples of section 2 that exercise every production kind
(Examples 7, 8, 9, 19, 20). The general statement is listed as not proved. -/
theorem subjects_well_formed_examples :
    subjectsWellFormed (graphOrEmpty example07) = true ∧
    subjectsWellFormed (graphOrEmpty example08) = true ∧
    subjectsWellFormed (graphOrEmpty example09) = true ∧
    subjectsWellFormed (graphOrEmpty example19) = true ∧
    subjectsWellFormed (graphOrEmpty example20) = true ∧
    (graphOrEmpty example19).length = 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## "SHOULD be in Normal Form C" (7.2.11, 7.2.16, 7.2.17 step 4, 7.2.21)

The literal values made from property attributes (7.2.11, 7.2.21), from text events (7.2.16)
and from the XML literal string (7.2.17) "SHOULD be in Normal Form C [NFC]".  Unicode
normalisation needs the Unicode character database, so the test "is in NFC" is a parameter.
A SHOULD does not change the graph; the model reports the literal values that violate it. -/

/-- The literal values of a graph (plain and typed literal objects). -/
def literalValues (g : List Triple) : List String :=
  g.filterMap fun t => match t.o with
    | .plain v _ => some v
    | .typed v _ => some v
    | _ => none

/-- The literal values that violate the NFC recommendation, given an NFC test. -/
def nfcViolations (isNFC : String → Bool) (g : List Triple) : List String :=
  (literalValues g).filter fun v => !isNFC v

/-- A sample NFC test for the checks (not Unicode normalisation): rejects the decomposed
sequence `e` + COMBINING ACUTE ACCENT, which NFC composes to `é`. -/
def sampleIsNFC (s : String) : Bool :=
  let rec go : List Char → Bool
    | [] => true
    | 'e' :: c :: rest => c.toNat != 0x301 && go (c :: rest)
    | _ :: rest => go rest
  go s.toList

/-- NFC check on two outputs: the composed `Dürst` passes, a decomposed `é` is reported. -/
theorem nfc_examples :
    nfcViolations sampleIsNFC (graphOrEmpty (rdfDoc "http://example.org/d" [] [
      rE "Description" [rA "about" "http://example.org/x", egA "n" "Dürst"] []])) = [] ∧
    nfcViolations sampleIsNFC (graphOrEmpty (rdfDoc "http://example.org/d" [] [
      rE "Description" [rA "about" "http://example.org/x"] (ind [
        egE "n" [] [tx (String.ofList ['A', 'n', 'd', 'r', 'e', Char.ofNat 0x301])]])])) =
      [String.ofList ['A', 'n', 'd', 'r', 'e', Char.ofNat 0x301]] := by
  constructor <;> decide +kernel

/-! ## Informative notes of §6.1.8 / §6.1.9 -/

/-- §6.1.8 / §6.1.9 Interoperability Note: "Literals beginning with a Unicode combining
character are allowed": a literal starting with U+0301 is produced unchanged. -/
theorem combining_character_literal_allowed :
    checkPos (rdfDoc "http://example.org/d" [] [
      rE "Description" [rA "about" "http://example.org/x"] (ind [
        egE "p" [] [tx (String.ofList [Char.ofNat 0x301, 'b'])]])]) [] [
      T (I "http://example.org/x") (egNS ++ "p") (L (String.ofList [Char.ofNat 0x301, 'b']))] =
      true := by decide +kernel

/-- §6.1.9 Implementation Note: "The syntax mapping used in this document occurs after this,
so the whiteSpace facet formally has no further effect": the lexical form of a typed literal
is the text event's string-value, white space included. -/
theorem whitespace_facet_no_effect :
    checkPos (rdfDoc "http://example.org/d" [] [
      rE "Description" [rA "about" "http://example.org/x"] (ind [
        egE "p" [rA "datatype" (xsdNS ++ "integer")] [tx " 10 "]])]) [] [
      T (I "http://example.org/x") (egNS ++ "p") (TL " 10 " (xsdNS ++ "integer"))] = true := by
  decide +kernel

/-! ## §8 Serializing an RDF Graph to RDF/XML -/

/-- §8 recommended split of a property IRI, for a given class "Letter or '_'"
(`isLetterOrUnderscore`): "split it after the last XML non-NCName character, ensuring that the
first character of the name is a Letter or '_'. If the URI ends in a non-NCName character then
throw a "this graph cannot be serialized in RDF/XML" exception or error".  Leading NCName
characters that may not start the name are moved to the namespace part.  The literal reading
of "Letter" is XML 1.0 production [84] (`isXmlLetter` below). -/
def qnameSplitWith (isLetterOrUnderscore : Char → Bool) (iri : String) :
    Option (String × String) :=
  let r := iri.toList.reverse
  let localRev := r.takeWhile isNCNameChar
  let nsPart := (r.drop localRev.length).reverse
  let local0 := localRev.reverse
  let skipped := local0.takeWhile fun c => !isLetterOrUnderscore c
  match local0.drop skipped.length with
  | [] => none
  | l => some (String.ofList (nsPart ++ skipped), String.ofList l)

/-- §8 the three kinds of graph that cannot be serialised, with the Letter class as a
parameter. -/
def serializableWith (isLetterOrUnderscore : Char → Bool) (g : List Triple) : Bool :=
  g.all fun t =>
    (qnameSplitWith isLetterOrUnderscore t.p).isSome && !syntaxTerms.contains t.p &&
    (match t.o with | .typed _ d => d != rdf "HTML" | _ => true)

/-- XML 1.0 (Fifth Edition) Appendix B, production [85] BaseChar (202 ranges, transcribed
mechanically from the saved specification text). -/
def xmlBaseCharRanges : List (Nat × Nat) :=
  [(0x0041, 0x005A), (0x0061, 0x007A), (0x00C0, 0x00D6), (0x00D8, 0x00F6), (0x00F8, 0x00FF),
   (0x0100, 0x0131), (0x0134, 0x013E), (0x0141, 0x0148), (0x014A, 0x017E), (0x0180, 0x01C3),
   (0x01CD, 0x01F0), (0x01F4, 0x01F5), (0x01FA, 0x0217), (0x0250, 0x02A8), (0x02BB, 0x02C1),
   (0x0386, 0x0386), (0x0388, 0x038A), (0x038C, 0x038C), (0x038E, 0x03A1), (0x03A3, 0x03CE),
   (0x03D0, 0x03D6), (0x03DA, 0x03DA), (0x03DC, 0x03DC), (0x03DE, 0x03DE), (0x03E0, 0x03E0),
   (0x03E2, 0x03F3), (0x0401, 0x040C), (0x040E, 0x044F), (0x0451, 0x045C), (0x045E, 0x0481),
   (0x0490, 0x04C4), (0x04C7, 0x04C8), (0x04CB, 0x04CC), (0x04D0, 0x04EB), (0x04EE, 0x04F5),
   (0x04F8, 0x04F9), (0x0531, 0x0556), (0x0559, 0x0559), (0x0561, 0x0586), (0x05D0, 0x05EA),
   (0x05F0, 0x05F2), (0x0621, 0x063A), (0x0641, 0x064A), (0x0671, 0x06B7), (0x06BA, 0x06BE),
   (0x06C0, 0x06CE), (0x06D0, 0x06D3), (0x06D5, 0x06D5), (0x06E5, 0x06E6), (0x0905, 0x0939),
   (0x093D, 0x093D), (0x0958, 0x0961), (0x0985, 0x098C), (0x098F, 0x0990), (0x0993, 0x09A8),
   (0x09AA, 0x09B0), (0x09B2, 0x09B2), (0x09B6, 0x09B9), (0x09DC, 0x09DD), (0x09DF, 0x09E1),
   (0x09F0, 0x09F1), (0x0A05, 0x0A0A), (0x0A0F, 0x0A10), (0x0A13, 0x0A28), (0x0A2A, 0x0A30),
   (0x0A32, 0x0A33), (0x0A35, 0x0A36), (0x0A38, 0x0A39), (0x0A59, 0x0A5C), (0x0A5E, 0x0A5E),
   (0x0A72, 0x0A74), (0x0A85, 0x0A8B), (0x0A8D, 0x0A8D), (0x0A8F, 0x0A91), (0x0A93, 0x0AA8),
   (0x0AAA, 0x0AB0), (0x0AB2, 0x0AB3), (0x0AB5, 0x0AB9), (0x0ABD, 0x0ABD), (0x0AE0, 0x0AE0),
   (0x0B05, 0x0B0C), (0x0B0F, 0x0B10), (0x0B13, 0x0B28), (0x0B2A, 0x0B30), (0x0B32, 0x0B33),
   (0x0B36, 0x0B39), (0x0B3D, 0x0B3D), (0x0B5C, 0x0B5D), (0x0B5F, 0x0B61), (0x0B85, 0x0B8A),
   (0x0B8E, 0x0B90), (0x0B92, 0x0B95), (0x0B99, 0x0B9A), (0x0B9C, 0x0B9C), (0x0B9E, 0x0B9F),
   (0x0BA3, 0x0BA4), (0x0BA8, 0x0BAA), (0x0BAE, 0x0BB5), (0x0BB7, 0x0BB9), (0x0C05, 0x0C0C),
   (0x0C0E, 0x0C10), (0x0C12, 0x0C28), (0x0C2A, 0x0C33), (0x0C35, 0x0C39), (0x0C60, 0x0C61),
   (0x0C85, 0x0C8C), (0x0C8E, 0x0C90), (0x0C92, 0x0CA8), (0x0CAA, 0x0CB3), (0x0CB5, 0x0CB9),
   (0x0CDE, 0x0CDE), (0x0CE0, 0x0CE1), (0x0D05, 0x0D0C), (0x0D0E, 0x0D10), (0x0D12, 0x0D28),
   (0x0D2A, 0x0D39), (0x0D60, 0x0D61), (0x0E01, 0x0E2E), (0x0E30, 0x0E30), (0x0E32, 0x0E33),
   (0x0E40, 0x0E45), (0x0E81, 0x0E82), (0x0E84, 0x0E84), (0x0E87, 0x0E88), (0x0E8A, 0x0E8A),
   (0x0E8D, 0x0E8D), (0x0E94, 0x0E97), (0x0E99, 0x0E9F), (0x0EA1, 0x0EA3), (0x0EA5, 0x0EA5),
   (0x0EA7, 0x0EA7), (0x0EAA, 0x0EAB), (0x0EAD, 0x0EAE), (0x0EB0, 0x0EB0), (0x0EB2, 0x0EB3),
   (0x0EBD, 0x0EBD), (0x0EC0, 0x0EC4), (0x0F40, 0x0F47), (0x0F49, 0x0F69), (0x10A0, 0x10C5),
   (0x10D0, 0x10F6), (0x1100, 0x1100), (0x1102, 0x1103), (0x1105, 0x1107), (0x1109, 0x1109),
   (0x110B, 0x110C), (0x110E, 0x1112), (0x113C, 0x113C), (0x113E, 0x113E), (0x1140, 0x1140),
   (0x114C, 0x114C), (0x114E, 0x114E), (0x1150, 0x1150), (0x1154, 0x1155), (0x1159, 0x1159),
   (0x115F, 0x1161), (0x1163, 0x1163), (0x1165, 0x1165), (0x1167, 0x1167), (0x1169, 0x1169),
   (0x116D, 0x116E), (0x1172, 0x1173), (0x1175, 0x1175), (0x119E, 0x119E), (0x11A8, 0x11A8),
   (0x11AB, 0x11AB), (0x11AE, 0x11AF), (0x11B7, 0x11B8), (0x11BA, 0x11BA), (0x11BC, 0x11C2),
   (0x11EB, 0x11EB), (0x11F0, 0x11F0), (0x11F9, 0x11F9), (0x1E00, 0x1E9B), (0x1EA0, 0x1EF9),
   (0x1F00, 0x1F15), (0x1F18, 0x1F1D), (0x1F20, 0x1F45), (0x1F48, 0x1F4D), (0x1F50, 0x1F57),
   (0x1F59, 0x1F59), (0x1F5B, 0x1F5B), (0x1F5D, 0x1F5D), (0x1F5F, 0x1F7D), (0x1F80, 0x1FB4),
   (0x1FB6, 0x1FBC), (0x1FBE, 0x1FBE), (0x1FC2, 0x1FC4), (0x1FC6, 0x1FCC), (0x1FD0, 0x1FD3),
   (0x1FD6, 0x1FDB), (0x1FE0, 0x1FEC), (0x1FF2, 0x1FF4), (0x1FF6, 0x1FFC), (0x2126, 0x2126),
   (0x212A, 0x212B), (0x212E, 0x212E), (0x2180, 0x2182), (0x3041, 0x3094), (0x30A1, 0x30FA),
   (0x3105, 0x312C), (0xAC00, 0xD7A3)]

/-- XML 1.0 (Fifth Edition) Appendix B, production [86] Ideographic. -/
def xmlIdeographicRanges : List (Nat × Nat) :=
  [(0x4E00, 0x9FA5), (0x3007, 0x3007), (0x3021, 0x3029)]

/-- XML 1.0 (Fifth Edition) Appendix B [84] `Letter ::= BaseChar | Ideographic`. -/
def isXmlLetter (c : Char) : Bool :=
  (xmlBaseCharRanges ++ xmlIdeographicRanges).any fun r => r.1 ≤ c.toNat && c.toNat ≤ r.2

/-- §8 "a Letter or '_'". -/
def isXmlLetterOrUnderscore (c : Char) : Bool := isXmlLetter c || c == '_'

/-- §8 split with XML's Letter class, as written. -/
def qnameSplitXml (iri : String) : Option (String × String) :=
  qnameSplitWith isXmlLetterOrUnderscore iri

/-- §8 the graphs that cannot be serialised, with XML's Letter class. -/
def serializableXml (g : List Triple) : Bool := serializableWith isXmlLetterOrUnderscore g

/-- §8 with the Letter class of XML 1.0: digits, `-` and `.` are not letters; `é` (U+00E9) is a
BaseChar; U+2C00 (an NCName start character in the Fifth Edition) is not a Letter, so the two
readings of "Letter or '_'" split `…/ⰀX` differently. -/
theorem qnameSplitXml_examples :
    qnameSplitXml "http://example.org/stuff/1.0/editor" =
      some ("http://example.org/stuff/1.0/", "editor") ∧
    qnameSplitXml "http://example.org/a/" = none ∧
    qnameSplitXml "http://example.org/1abc" = some ("http://example.org/1", "abc") ∧
    qnameSplitXml "http://example.org/_x" = some ("http://example.org/", "_x") ∧
    qnameSplitXml "http://example.org/é" = some ("http://example.org/", "é") ∧
    qnameSplitXml (String.ofList ("http://e/".toList ++ [Char.ofNat 0x2C00, 'X'])) =
      some (String.ofList ("http://e/".toList ++ [Char.ofNat 0x2C00]), "X") ∧
    qnameSplitWith isNCNameStartChar (String.ofList ("http://e/".toList ++ [Char.ofNat 0x2C00, 'X'])) =
      some ("http://e/", String.ofList [Char.ofNat 0x2C00, 'X']) ∧
    serializableXml [T (I "http://e/x") (rdf "li") (L "v")] = false ∧
    serializableXml [T (I "http://e/x") "http://e/p" (TL "<b/>" (rdf "HTML"))] = false ∧
    serializableXml [T (I "http://e/x") "http://e/p" (L "v")] = true := by
  decide

/-- An ASCII-only instance of the Letter class: `[A-Za-z_]`. -/
def asciiLetterOrUnderscore (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || c == '_'

theorem qnameSplitWith_examples :
    qnameSplitWith asciiLetterOrUnderscore "http://example.org/stuff/1.0/editor" =
      some ("http://example.org/stuff/1.0/", "editor") ∧
    qnameSplitWith asciiLetterOrUnderscore "http://example.org/a/" = none ∧
    qnameSplitWith asciiLetterOrUnderscore "http://example.org/p-1" =
      some ("http://example.org/", "p-1") ∧
    qnameSplitWith asciiLetterOrUnderscore "http://example.org/123" = none ∧
    serializableWith asciiLetterOrUnderscore [T (I "http://e/x") (rdf "about") (L "v")] = false := by
  decide

/-- XSD `whiteSpace` processing that a lexical form would undergo: for `xsd:string` none
(preserve), for `xsd:normalizedString` "replace", for the other XSD datatypes "collapse"
(XML Schema Part 2). A form "does not require whitespace processing" if it is unchanged. -/
def needsNoWhitespaceProcessing (datatype value : String) : Bool :=
  let cs := value.toList
  if datatype == xsdNS ++ "string" then true
  else if datatype == xsdNS ++ "normalizedString" then
    !(cs.any fun c => c == '\t' || c == '\n' || c == '\r')
  else
    let rec noDoubleSpace : List Char → Bool
      | ' ' :: ' ' :: _ => false
      | _ :: rest => noDoubleSpace rest
      | [] => true
    !(cs.any fun c => c == '\t' || c == '\n' || c == '\r') && cs.head? != some ' ' &&
      cs.getLast? != some ' ' && noDoubleSpace cs

/-- §8 Implementation Note (Informative): "When an RDF graph is serialized to RDF/XML and has
an XML Schema Datatype (XSD), it SHOULD be written in a form that does not require whitespace
processing": the typed literals with an XSD datatype whose lexical form a serialiser should
not write as is. -/
def xsdWhitespaceWarnings (g : List Triple) : List Term :=
  (g.map (·.o)).filter fun o => match o with
    | .typed v d => startsWithS d xsdNS && !needsNoWhitespaceProcessing d v
    | _ => false

theorem xsd_whitespace_examples :
    xsdWhitespaceWarnings [T (I "http://e/x") "http://e/p" (TL " 10 " (xsdNS ++ "integer")),
      T (I "http://e/x") "http://e/p" (TL "10" (xsdNS ++ "integer")),
      T (I "http://e/x") "http://e/p" (TL " a  b " (xsdNS ++ "string")),
      T (I "http://e/x") "http://e/p" (TL "a\tb" (xsdNS ++ "normalizedString"))] =
      [TL " 10 " (xsdNS ++ "integer"), TL "a\tb" (xsdNS ++ "normalizedString")] := by
  decide

end Owl2Verify.SemWeb.Full.RdfXml
