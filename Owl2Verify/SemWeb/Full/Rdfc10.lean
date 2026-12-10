import Owl2Verify.SemWeb.RdfModel

/-!
  Owl2Verify.SemWeb.Full.Rdfc10

  Complete Lean translation of
  **RDF Dataset Canonicalization: A Standard RDF Dataset Canonicalization Algorithm**
  (RDFC-1.0), W3C Recommendation 21 May 2024 (https://www.w3.org/TR/rdf-canon/), the whole
  algorithm as executable Lean functions:
  * §3 terminology (strings, terms, quads, datasets, mention sets, canonicalized dataset);
  * §4.2 canonicalization state, §4.3 blank node identifier issuer state;
  * §4.4.3 Canonicalization Algorithm, steps 1 to 7;
  * §4.5.2 Issue Identifier, §4.6.3 Hash First Degree Quads, §4.7.3 Hash Related Blank Node,
    §4.8.3 Hash N-Degree Quads (with the permutation search and both early exits);
  * §5 serialization and Appendix A canonical N-Quads (escaping of literals);
  * §4.4.3 / §7.1 defence against poison datasets, as a budget ("fuel") whose exhaustion
    raises an error.

  Parameters (explicit, never axioms; see `Params`):
  * the hash algorithm (§3.1 "hash algorithm": SHA-256 by default, SHA-384 required): a
    function from strings to strings;
  * the Unicode code point order of strings (§3.2): a Boolean "less than" on strings, with the
    properties the text assumes stated in `IsStrictTotalOrder`; `cpLt` is a reference
    implementation, proved to have them;
  * the limits of the poison guard (`Guard`).

  Validation uses the stand-in hash `idHash` (the identity, trivially injective).  With it,
  the hashes, and therefore the order in which blank nodes with distinct hashes receive
  canonical labels, DIFFER from the official ones (which use SHA-256); hash *inputs*, and
  everything not depending on the order of distinct hashes, are checked exactly.

  Core Lean 4 only (imports the earlier fragment module only to restate its headline finding
  against this translation).  See audit/semweb/coverage/rdfc10.md for the coverage table.
-/

namespace Owl2Verify.SemWeb.Full.Rdfc10

/-! ## §3.2 Strings and Unicode code point order -/

/-- §3.2 "A string is a sequence of zero or more Unicode characters."  Represented as the
    list of the characters' code points. -/
abbrev Str := List Nat

/-- Convert a Lean string literal to a `Str` (its code points). -/
def str (s : String) : Str := s.toList.map Char.toNat

/-- Convert back, for display. -/
def Str.toText (s : Str) : String := String.ofList (s.map Char.ofNat)

/-- A Unicode scalar value (a code point that is not a surrogate).  Strings of RDF terms are
    sequences of such values (RDF 1.1 Concepts §3.2/§3.3, via the cited specifications). -/
def isUnicodeScalar (c : Nat) : Bool := c < 0xD800 || (0xE000 ≤ c && c ≤ 0x10FFFF)

/-- §3.2 "Unicode code point order ... a total ordering of strings comparing code points"
    (Unicode Codepoint Collation of XPath Functions): reference implementation, the
    lexicographic order on code point sequences, a proper prefix being smaller. -/
def cpLt : Str → Str → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else cpLt as bs

/-- The properties §3.2 states of the order: it is a total ordering of strings (taken
    strictly: irreflexive, transitive, and any two different strings are comparable). -/
structure IsStrictTotalOrder (lt : Str → Str → Bool) : Prop where
  irrefl : ∀ a, lt a a = false
  trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true
  total : ∀ a b, a ≠ b → lt a b = true ∨ lt b a = true

theorem cpLt_irrefl : ∀ a : Str, cpLt a a = false
  | [] => rfl
  | a :: as => by simp [cpLt, cpLt_irrefl as]

theorem cpLt_trans : ∀ a b c : Str, cpLt a b = true → cpLt b c = true → cpLt a c = true
  | [], [], _, h, _ => by simp [cpLt] at h
  | [], _ :: _, [], _, h => by simp [cpLt] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [cpLt] at h
  | _ :: _, _ :: _, [], _, h => by simp [cpLt] at h
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [cpLt] at h1 h2 ⊢
    by_cases a1 : x < y
    · by_cases a2 : y < z
      · simp [show x < z by omega]
      · by_cases a3 : z < y
        · simp [a2, a3] at h2
        · simp [show x < z by omega]
    · by_cases b1 : y < x
      · simp [a1, b1] at h1
      · have exy : x = y := by omega
        subst exy
        by_cases a2 : x < z
        · simp [a2]
        · by_cases a3 : z < x
          · simp [a2, a3] at h2
          · simp [a1, a2, a3] at h1 h2 ⊢
            exact cpLt_trans xs ys zs h1 h2

theorem cpLt_total : ∀ a b : Str, a ≠ b → cpLt a b = true ∨ cpLt b a = true
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => Or.inl rfl
  | _ :: _, [], _ => Or.inr rfl
  | x :: xs, y :: ys, h => by
    simp only [cpLt]
    by_cases a1 : x < y
    · simp [a1]
    · by_cases b1 : y < x
      · simp [b1]
      · have exy : x = y := by omega
        subst exy
        have hne : xs ≠ ys := fun e => h (by rw [e])
        simp [a1]
        exact cpLt_total xs ys hne

/-- The reference implementation satisfies the properties the text states. -/
theorem cpLt_isStrictTotalOrder : IsStrictTotalOrder cpLt :=
  ⟨cpLt_irrefl, cpLt_trans, cpLt_total⟩

/-- §3.2 note: "for UTF-8 encoded strings, comparing the byte sequences gives the same result
    as code point order".  Checked on one pair whose UTF-16 order is the reverse
    (U+FF61 vs U+1F600: UTF-16 compares 0xFF61 with the high surrogate 0xD83D). -/
example : cpLt [0xFF61] [0x1F600] = true := by decide

/-! ## §3.1 hash, hash algorithm -/

/-- §3.1 "hash algorithm: The default hash algorithm used by RDFC-1.0, namely, SHA-256 ...
    Implementations MUST support a parameter to define the hash algorithm, MUST support
    SHA-256 and SHA-384".  A PARAMETER: SHA-256/384 are not implemented here.  `digest m` is
    the §3.1 "hash": "The lowercase, hexadecimal representation of a message digest" of the
    message `m` (a string; the spec does not say how a string becomes bytes, see the
    coverage file, Observations). -/
structure HashAlgorithm where
  name : String
  digest : Str → Str

/-- A lowercase hexadecimal digit, §3.1 "hash". -/
def isLowerHexDigit (c : Nat) : Bool := (48 ≤ c && c ≤ 57) || (97 ≤ c && c ≤ 102)

/-- The property §3.1 "hash" states of a hash algorithm's output: lowercase hexadecimal.
    Collision resistance, the property the algorithm relies on implicitly ("the
    canonicalization algorithm is designed to cope with first-degree hash collisions", §7.2),
    has no mathematical statement and is not formalised. -/
def HashAlgorithm.LowerHex (H : HashAlgorithm) : Prop :=
  ∀ m, (H.digest m).all isLowerHexDigit = true

/-- The stand-in used for validation: the identity function.  It is injective, so equal
    hashes arise exactly from equal hash inputs, as with an ideal hash; it is NOT
    hexadecimal and orders hashes differently from SHA-256, so canonical labels computed
    with it differ from the official test vectors whenever they depend on that order. -/
def idHash : HashAlgorithm := ⟨"identity (validation stand-in)", id⟩

theorem idHash_injective : ∀ a b, idHash.digest a = idHash.digest b → a = b :=
  fun _ _ h => h

/-! ## §3.2 RDF terms, quads, datasets -/

/-- §3.2 RDF terms ([RDF11-CONCEPTS]): IRI, blank node, literal.
    A blank node is represented by its identifier under the §3.1 "input blank node
    identifier map" (written without `_:`): the map is therefore the identity and
    injective by construction.  A literal has a lexical form, a datatype IRI and an
    optional language tag. -/
inductive Term where
  | iri (i : Str)
  | blank (id : Str)
  | literal (lex : Str) (datatype : Str) (lang : Option Str)
  deriving DecidableEq, Repr

/-- §3.1 "quad: A tuple composed of subject, predicate, object, and graph name."
    `graphName = none` is the default graph (§4.4.1: "the graph component g is empty if
    and only if the triple < s, p, o > is in the default graph"). -/
structure Quad where
  subject : Term
  predicate : Term
  object : Term
  graphName : Option Term
  deriving DecidableEq, Repr

/-- §3.2 "RDF dataset ... For the purposes of this specification, an RDF dataset is
    considered to be a set of quads".  Represented as a list read as a set; the algorithm
    first removes duplicates (`Dataset.toSet`). -/
abbrev Dataset := List Quad

/-- Remove duplicates, keeping first occurrences (list → set). -/
def dedup {α : Type} [DecidableEq α] (l : List α) : List α :=
  l.foldl (fun acc a => if acc.contains a then acc else acc ++ [a]) []

def Dataset.toSet (D : Dataset) : Dataset := dedup D

def xsdString : Str := str "http://www.w3.org/2001/XMLSchema#string"
def rdfLangString : Str := str "http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"

/-- Well-formedness of an RDF 1.1 quad ([RDF11-CONCEPTS], cited in §3.2): subject an IRI or
    blank node, predicate an IRI, graph name (if any) an IRI or blank node; a literal has a
    language tag iff its datatype is rdf:langString, and the tag is non-empty; every string
    consists of Unicode scalar values.  The algorithm is defined on all quads (it is also
    run on generalized quads in practice); this predicate is used only to state which inputs
    the text covers. -/
def Term.wf : Term → Bool
  | .iri i => i.all isUnicodeScalar
  | .blank b => b.all isUnicodeScalar && !b.isEmpty
  | .literal l d g =>
    l.all isUnicodeScalar && d.all isUnicodeScalar &&
    (match g with
     | some t => d == rdfLangString && !t.isEmpty && t.all isUnicodeScalar
     | none => d != rdfLangString)

def Term.isIri : Term → Bool | .iri _ => true | _ => false
def Term.isBlank : Term → Bool | .blank _ => true | _ => false

def Quad.wf (q : Quad) : Bool :=
  q.subject.wf && q.predicate.wf && q.object.wf &&
  (q.subject.isIri || q.subject.isBlank) && q.predicate.isIri &&
  (match q.graphName with
   | some g => g.wf && (g.isIri || g.isBlank)
   | none => true)

/-- §3.1 "A node is mentioned in a quad if it is a component of that quad, as a subject,
    predicate, object, or graph name." -/
def Quad.components (q : Quad) : List Term :=
  [q.subject, q.predicate, q.object] ++ (match q.graphName with | some g => [g] | none => [])

def mentions (n : Term) (q : Quad) : Bool := q.components.contains n

/-- §3.1 "mention set: The set of all quads in a dataset that mention a node n ... Q[n]". -/
def mentionSet (D : Dataset) (n : Term) : Dataset := D.filter (mentions n)

/-- The blank node identifiers among the components of a quad, each once (§4.4.3 step 2.1
    "For each blank node that is a component of Q"; see Observations for the reading
    "each blank node", not "each component"). -/
def Quad.blankIds (q : Quad) : List Str :=
  dedup (q.components.filterMap fun | .blank b => some b | _ => none)

/-! ## Ordered maps (Infra) and sorting -/

/-- An ordered map from strings, as a list of entries in insertion order. -/
abbrev OMap (α : Type) := List (Str × α)

/-- Append `v` to the list stored at key `k`, creating a new entry (at the end) if
    necessary ("Append n to the value associated to h ... creating a new entry if
    necessary", §4.4.3 step 3.2; also §4.4.3 step 2.1, §4.8.3 step 3.1.2). -/
def OMap.append {α : Type} (m : OMap (List α)) (k : Str) (v : α) : OMap (List α) :=
  match m with
  | [] => [(k, [v])]
  | (k', vs) :: rest => if k' = k then (k', vs ++ [v]) :: rest else (k', vs) :: OMap.append rest k v

/-- Remove the entry for a key (§4.4.3 step 4.3). -/
def OMap.erase {α : Type} (m : OMap α) (k : Str) : OMap α := m.filter (fun e => e.1 != k)

def OMap.find? {α : Type} (m : OMap α) (k : Str) : Option α := m.lookup k

/-- Insert `x` into a list sorted by `key` under `lt`, after every element whose key is not
    greater (so the sort below is stable). -/
def insertSorted {α : Type} (lt : Str → Str → Bool) (key : α → Str) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt (key x) (key y) then x :: y :: ys else y :: insertSorted lt key x ys

/-- "code point ordered by ...": stable insertion sort by a string key under the order
    parameter `lt`.  Where keys are equal the text gives no order; stability (input order)
    is our choice, recorded in the Observations. -/
def sortBy {α : Type} (lt : Str → Str → Bool) (key : α → Str) (l : List α) : List α :=
  l.foldl (fun acc x => insertSorted lt key x acc) []

theorem insertSorted_length {α : Type} (lt : Str → Str → Bool) (key : α → Str) (x : α) :
    ∀ l : List α, (insertSorted lt key x l).length = l.length + 1
  | [] => rfl
  | y :: ys => by
    unfold insertSorted
    split
    · rfl
    · simp [insertSorted_length lt key x ys]

theorem sortBy_length_aux {α : Type} (lt : Str → Str → Bool) (key : α → Str) :
    ∀ (l acc : List α),
      (l.foldl (fun acc x => insertSorted lt key x acc) acc).length = acc.length + l.length
  | [], acc => rfl
  | x :: xs, acc => by
    simp only [List.foldl]
    rw [sortBy_length_aux lt key xs, insertSorted_length]
    simp; omega

/-- Sorting keeps the number of elements. -/
theorem sortBy_length {α : Type} (lt : Str → Str → Bool) (key : α → Str) (l : List α) :
    (sortBy lt key l).length = l.length := by
  unfold sortBy; rw [sortBy_length_aux]; simp

/-- Lists of elements in key order. -/
def sortedBy {α : Type} (lt : Str → Str → Bool) (key : α → Str) : List α → Bool
  | x :: y :: rest => !lt (key y) (key x) && sortedBy lt key (y :: rest)
  | _ => true


/-! ## Appendix A. A Canonical form of N-Quads (and §3.1 "canonical n-quads form") -/

/-- Appendix A "HEX MUST use only digits ([0-9]) and uppercase letters ([A-F])". -/
def hexUpper (n : Nat) : Nat := if n < 10 then 48 + n else 55 + n

/-- Appendix A: UCHAR "using a lowercase \u with 4 HEXes". -/
def uchar4 (c : Nat) : Str :=
  [92, 117, hexUpper (c / 4096 % 16), hexUpper (c / 256 % 16), hexUpper (c / 16 % 16), hexUpper (c % 16)]

/-- [XML11] production Char ::= [#x1-#xD7FF] | [#xE000-#xFFFD] | [#x10000-#x10FFFF]. -/
def isXml11Char (c : Nat) : Bool :=
  (1 ≤ c && c ≤ 0xD7FF) || (0xE000 ≤ c && c ≤ 0xFFFD) || (0x10000 ≤ c && c ≤ 0x10FFFF)

/-- Appendix A, "Within STRING_LITERAL_QUOTE":
    * "Characters BS (U+0008), HT (U+0009), LF (U+000A), FF (U+000C), CR (U+000D), " (U+0022),
      and \ (U+005C) MUST be encoded using ECHAR."
    * "Characters in the range from U+0000 to U+0007, VT (U+000B), characters in the range
      from U+000E to U+001F, DEL (U+007F), and characters not matching the Char production
      from [XML11] MUST be represented by UCHAR using a lowercase \u with 4 HEXes."
    * "All characters not required to be represented by ECHAR or UCHAR MUST be represented
      by their native [UNICODE] representation." -/
def escapeChar (c : Nat) : Str :=
  if c = 0x08 then str "\\b"
  else if c = 0x09 then str "\\t"
  else if c = 0x0A then str "\\n"
  else if c = 0x0C then str "\\f"
  else if c = 0x0D then str "\\r"
  else if c = 0x22 then str "\\\""
  else if c = 0x5C then str "\\\\"
  else if c ≤ 0x07 || c = 0x0B || (0x0E ≤ c && c ≤ 0x1F) || c = 0x7F || !isXml11Char c then
    uchar4 c
  else [c]

def escapeString (s : Str) : Str := s.flatMap escapeChar

/-- Canonical N-Quads form of a term, blank nodes written with the label `lab` gives them:
    IRIREF `<…>` (characters native; Appendix A fixes no rule for IRIREF, see Observations),
    blank node `_:label`, literal STRING_LITERAL_QUOTE then `@lang`, or `^^<datatype>` unless
    the datatype is xsd:string ("Literals with the datatype
    http://www.w3.org/2001/XMLSchema#string MUST NOT use the datatype IRI part of the
    literal, and are represented using only STRING_LITERAL_QUOTE"). -/
def termNQ (lab : Str → Str) : Term → Str
  | .iri i => [60] ++ i ++ [62]
  | .blank b => str "_:" ++ lab b
  | .literal l d g =>
    [34] ++ escapeString l ++ [34] ++
    (match g with
     | some t => [64] ++ t
     | none => if d = xsdString then [] else str "^^" ++ [60] ++ d ++ [62])

/-- §3.1 "canonical n-quads form ... represents a graph name, if present, in the same manner
    as a subject, and each quad is terminated with a single LF"; Appendix A "White space MUST
    NOT be used except after subject, predicate, object, and graphLabel, each of which MUST be
    a single space", "The token EOL MUST be a single LF", "The final EOL MUST be provided". -/
def quadNQ (lab : Str → Str) (q : Quad) : Str :=
  termNQ lab q.subject ++ [32] ++ termNQ lab q.predicate ++ [32] ++ termNQ lab q.object ++ [32] ++
  (match q.graphName with | some g => termNQ lab g ++ [32] | none => []) ++ [46, 10]

/-! ## §4.3 Blank Node Identifier Issuer State and §4.5 Issue Identifier -/

/-- Decimal representation of the identifier counter ("the string value of identifier
    counter", §4.5.2 step 2). -/
def natStr (n : Nat) : Str := str (toString n)

/-- §4.3: an identifier issuer's state: "identifier prefix", "identifier counter" ("It is
    initialized to 0"), "issued identifiers map: An ordered map that relates blank node
    identifiers to issued identifiers". -/
structure IdentifierIssuer where
  identifierPrefix : Str
  identifierCounter : Nat
  issuedIdentifiersMap : OMap Str
  deriving DecidableEq, Repr

/-- A new issuer with the given prefix (counter 0, empty map). -/
def IdentifierIssuer.new (p : Str) : IdentifierIssuer := ⟨p, 0, []⟩

/-- The identifier issued for `existing`, if any. -/
def IdentifierIssuer.issued? (I : IdentifierIssuer) (existing : Str) : Option Str :=
  I.issuedIdentifiersMap.find? existing

/-- §4.5.2 Issue Identifier: "1. If there is a map entry for existing identifier in issued
    identifiers map of I, return it. 2. Generate issued identifier by concatenating identifier
    prefix with the string value of identifier counter. 3. Add an entry mapping existing
    identifier to issued identifier to the issued identifiers map of I. 4. Increment
    identifier counter. 5. Return issued identifier."  The issuer is updated in place in the
    text; here the updated issuer is returned with the identifier. -/
def issueIdentifier (I : IdentifierIssuer) (existing : Str) : Str × IdentifierIssuer :=
  match I.issued? existing with
  | some id => (id, I)
  | none =>
    let issued := I.identifierPrefix ++ natStr I.identifierCounter
    (issued, { I with issuedIdentifiersMap := I.issuedIdentifiersMap ++ [(existing, issued)],
                      identifierCounter := I.identifierCounter + 1 })

/-- §4.3 example: "c14n is a proper initial value for the identifier prefix that would produce
    blank node identifiers like c14n1" (the second issued identifier). -/
example :
    let I1 := (issueIdentifier (.new (str "c14n")) (str "e0")).2
    (issueIdentifier I1 (str "e3")).1 = str "c14n1" := by decide

/-- Issuing an identifier twice gives the same identifier and leaves the issuer unchanged the
    second time ("to prevent issuance of more than one new identifier per existing
    identifier", §4.3). -/
theorem issue_idempotent (I : IdentifierIssuer) (x : Str) :
    let r := issueIdentifier I x
    issueIdentifier r.2 x = r := by
  simp only [issueIdentifier, IdentifierIssuer.issued?, OMap.find?]
  cases h : I.issuedIdentifiersMap.lookup x with
  | some v => simp [h]
  | none => simp [List.lookup_append, h]

/-- The counter equals the number of issued identifiers, for every issuer reached from a new
    one (invariant of §4.5.2 steps 3-4). -/
def IdentifierIssuer.Inv (I : IdentifierIssuer) : Prop :=
  I.identifierCounter = I.issuedIdentifiersMap.length

theorem issue_inv (I : IdentifierIssuer) (x : Str) (h : I.Inv) : (issueIdentifier I x).2.Inv := by
  unfold issueIdentifier
  cases I.issued? x with
  | some v => exact h
  | none => simp [IdentifierIssuer.Inv] at *; omega

/-! ## §4.2 Canonicalization State, §3.1 canonicalized dataset -/

/-- §4.2 canonicalization state: "blank node to quads map: A map that relates a blank node
    identifier to the quads in which they appear in the input dataset"; "hash to blank nodes
    map: A map that relates a hash to a list of blank node identifiers"; "canonical issuer: An
    identifier issuer, initialized with the prefix c14n". -/
structure CanonicalizationState where
  blankNodeToQuads : OMap (List Quad)
  hashToBlankNodes : OMap (List Str)
  canonicalIssuer : IdentifierIssuer
  deriving Repr

/-- §3.1 "A canonicalized dataset is the combination of the following: an RDF dataset — the
    input dataset, the input blank node identifier map — mapping blank nodes in the input
    dataset to blank node identifiers, and the issued identifiers map from the canonical
    issuer — mapping identifiers in the input dataset to canonical identifiers". -/
structure CanonicalizedDataset where
  inputDataset : Dataset
  inputBlankNodeIdentifierMap : OMap Str
  issuedIdentifiersMap : OMap Str
  deriving Repr

/-- The quads mentioning a blank node identifier, from the blank node to quads map. -/
def CanonicalizationState.quadsFor (st : CanonicalizationState) (n : Str) : List Quad :=
  (st.blankNodeToQuads.find? n).getD []

/-! ## §4.6 Hash First Degree Quads -/

/-- The label of a blank node in §4.6.3 step 3.1.1.1: "If the blank node's existing blank node
    identifier matches the reference blank node identifier then use the blank node identifier
    a, otherwise, use the blank node identifier z." -/
def firstDegreeLabel (reference : Str) (b : Str) : Str := if b = reference then str "a" else str "z"

/-- §4.6.3 steps 1-3: "nquads", the quads of the reference blank node's map entry serialized
    in canonical n-quads form with the special rule (unsorted). -/
def firstDegreeNQuads (st : CanonicalizationState) (reference : Str) : List Str :=
  (st.quadsFor reference).map (quadNQ (firstDegreeLabel reference))

/-- §4.6.3 steps 4-5 hash input: "Sort nquads in Unicode code point order", concatenated. -/
def hashFirstDegreeQuadsInput (lt : Str → Str → Bool) (st : CanonicalizationState)
    (reference : Str) : Str :=
  (sortBy lt id (firstDegreeNQuads st reference)).flatten

/-! ## Parameters, guard against poison datasets, errors -/

/-- §4.4.3 "Implementations MUST defend against potential denial-of-service attacks by raising
    suitable exceptions and terminating early"; §7.1 suggests "a configurable limit on the
    number of iterations of steps performed in the algorithm, particularly recursive steps and
    permutations of long lists"; the Note to §4.4.3 suggests "limits on the number of calls to
    4.8 Hash N-Degree Quads based on the number of blank nodes".  The limits are parameters.
    * `maxCallsPerBlankNode`: total calls to Hash N-Degree Quads allowed, per blank node of the
      input (the Note's suggestion);
    * `maxPermutations`: total permutations explored in §4.8.3 step 5.4. -/
structure Guard where
  maxCallsPerBlankNode : Nat
  maxPermutations : Nat
  deriving Repr

/-- All parameters of the translation. -/
structure Params where
  /-- §3.1 hash algorithm. -/
  hash : HashAlgorithm
  /-- §3.2 Unicode code point order (strict). -/
  lt : Str → Str → Bool
  /-- §4.4.3/§7.1 poison guard. -/
  guard : Guard
  /-- Whether the early exits of §4.8.3 steps 5.4.4.3 and 5.4.5.5 are taken (`true` is the
      text; `false` serves only to check on examples that they do not change the result,
      see `early_exit_irrelevant`). -/
  earlyExit : Bool

/-- The parameters for validation: identity stand-in hash, code point order, generous limits. -/
def testParams : Params := ⟨idHash, cpLt, ⟨20, 1000⟩, true⟩

/-- §4.6.3 Hash First Degree Quads, step 5: "Return the hash that results from passing the
    sorted and concatenated nquads through the hash algorithm." -/
def hashFirstDegreeQuads (P : Params) (st : CanonicalizationState) (reference : Str) : Str :=
  P.hash.digest (hashFirstDegreeQuadsInput P.lt st reference)

/-- Errors ("raising suitable exceptions", §4.4.3). -/
inductive CanonError where
  /-- The poison guard fired: the budget of Hash N-Degree Quads calls was used up. -/
  | tooManyCalls
  /-- The poison guard fired: the budget of permutations was used up. -/
  | tooManyPermutations
  /-- The recursion depth bound of §4.8.3 was reached (modelling fuel, see
      `hashNDegreeQuads`; never reached on the checked inputs). -/
  | depthExceeded
  deriving DecidableEq, Repr

/-- Remaining budget of the guard. -/
structure Budget where
  calls : Nat
  perms : Nat
  deriving DecidableEq, Repr

/-- The algorithm's monad: state = remaining budget, errors = `CanonError`. -/
abbrev M := StateT Budget (Except CanonError)

def tickCall : M Unit := do
  let b ← get
  match b.calls with
  | 0 => throw .tooManyCalls
  | k + 1 => set { b with calls := k }

def tickPerm : M Unit := do
  let b ← get
  match b.perms with
  | 0 => throw .tooManyPermutations
  | k + 1 => set { b with perms := k }

/-! ## §4.7 Hash Related Blank Node -/

/-- The position strings of §4.7.3 / §4.8.3 step 3.1.1: "s, o, or g". -/
inductive Position where
  | s | o | g
  deriving DecidableEq, Repr

def Position.toStr : Position → Str
  | .s => str "s"
  | .o => str "o"
  | .g => str "g"

/-- "the value of the predicate in quad" (§4.7.3 step 2): the IRI string.  For a predicate
    that is not an IRI (outside RDF 1.1, see `Quad.wf`) we use its N-Quads form. -/
def predicateValue (q : Quad) : Str :=
  match q.predicate with
  | .iri i => i
  | t => termNQ id t

/-- §4.7.3 Hash Related Blank Node, steps 1-4 (the hash input):
    "1. Initialize a string input to the value of position.
     2. If position is not g, append <, the value of the predicate in quad, and > to input.
     3. If there is a canonical identifier for related, or an identifier issued by issuer,
        append the string _:, followed by that identifier (using the canonical identifier if
        present, otherwise the one issued by issuer) to input.
     4. Otherwise, append the result of the Hash First Degree Quads algorithm, passing related
        to input." -/
def hashRelatedBlankNodeInput (P : Params) (st : CanonicalizationState) (related : Str)
    (quad : Quad) (issuer : IdentifierIssuer) (position : Position) : Str :=
  let input := position.toStr
  let input := if position = .g then input else input ++ [60] ++ predicateValue quad ++ [62]
  match st.canonicalIssuer.issued? related, issuer.issued? related with
  | some c, _ => input ++ str "_:" ++ c
  | none, some t => input ++ str "_:" ++ t
  | none, none => input ++ hashFirstDegreeQuads P st related

/-- §4.7.3 step 5: "Return the hash that results from passing input through the hash
    algorithm." -/
def hashRelatedBlankNode (P : Params) (st : CanonicalizationState) (related : Str)
    (quad : Quad) (issuer : IdentifierIssuer) (position : Position) : Str :=
  P.hash.digest (hashRelatedBlankNodeInput P st related quad issuer position)

/-! ## §4.8 Hash N-Degree Quads -/

/-- "For each permutation p of blank node list" (§4.8.3 step 5.4).  The text does not fix the
    enumeration order; this one inserts the head at every position of each permutation of the
    tail (see Observations: the order can matter for the chosen issuer). -/
def permutations {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (permutations xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ x :: p.drop i

example : permutations [1, 2, 3] =
    [[1, 2, 3], [2, 1, 3], [2, 3, 1], [1, 3, 2], [3, 1, 2], [3, 2, 1]] := by decide

/-- The early-exit test of §4.8.3 steps 5.4.4.3 and 5.4.5.5: "If chosen path is not empty and
    the length of path is greater than or equal to the length of chosen path and path is
    greater than chosen path when considering code point order, then skip to the next
    permutation p." -/
def shouldSkip (lt : Str → Str → Bool) (chosenPath path : Str) : Bool :=
  !chosenPath.isEmpty && path.length ≥ chosenPath.length && lt chosenPath path

/-- §4.8.3 steps 1-3: "1. Create a new map H[n] for relating hashes to related blank nodes.
    2. Get a reference, quads, to the list of quads from the map entry for identifier in the
    blank node to quads map. 3. For each quad in quads: 3.1 For each component in quad, where
    component is the subject, object, or graph name, and it is a blank node that is not
    identified by identifier: 3.1.1 Set hash to the result of the Hash Related Blank Node
    algorithm, passing the blank node identifier for component as related, quad, issuer, and
    position as either s, o, or g based on whether component is a subject, object, graph name,
    respectively. 3.1.2 Add a mapping of hash to the blank node identifier for component to
    H[n], adding an entry as necessary." -/
def relatedHashMap (P : Params) (st : CanonicalizationState) (identifier : Str)
    (issuer : IdentifierIssuer) : OMap (List Str) :=
  (st.quadsFor identifier).foldl (fun hn quad =>
    let comps : List (Option Term × Position) :=
      [(some quad.subject, .s), (some quad.object, .o), (quad.graphName, .g)]
    comps.foldl (fun hn (c, pos) =>
      match c with
      | some (.blank related) =>
        if related = identifier then hn
        else hn.append (hashRelatedBlankNode P st related quad issuer pos) related
      | _ => hn) hn) []

/-- §4.8.3 Hash N-Degree Quads.  Inputs: the canonicalization state, the identifier, the path
    identifier issuer; output: "a hash and the identifier issuer used to help generate it".
    Steps 4-6 transcribed literally (the step numbers are in the comments), including the two
    early exits (5.4.4.3 and 5.4.5.5) and "5.6 Replace issuer, by reference, with chosen
    issuer".

    Modelling notes.
    * The first argument is a recursion-depth fuel: the text's recursion (step 5.4.5.1) has
      no stated bound.  Each recursive call is on a node that the issuer copy had not issued
      before step 5.4.4.2.2, so along any chain of nested calls the issuer grows strictly and
      the depth is at most the number of blank nodes; the main algorithm passes that number
      plus one (claimed, not proved; exhaustion raises `depthExceeded`).
    * Each call consumes one unit of the call budget and each permutation one unit of the
      permutation budget (the poison guard).
    * "by reference": the updated issuer is returned (no shared mutable state). -/
def hashNDegreeQuads (P : Params) (st : CanonicalizationState) :
    Nat → Str → IdentifierIssuer → M (Str × IdentifierIssuer)
  | 0, _, _ => throw .depthExceeded
  | depth + 1, identifier, issuer0 => do
    tickCall
    -- steps 1-3
    let hn := relatedHashMap P st identifier issuer0
    -- step 4: "Create an empty string, data to hash."
    let mut dataToHash : Str := []
    let mut issuer := issuer0
    -- step 5: "For each related hash to blank node list mapping in H[n], code point ordered by
    -- related hash:"
    for (relatedHash, blankNodeList) in sortBy P.lt (·.1) hn do
      -- 5.1 "Append the related hash to the data to hash."
      dataToHash := dataToHash ++ relatedHash
      -- 5.2 "Create a string chosen path." 5.3 "Create an unset chosen issuer variable."
      let mut chosenPath : Str := []
      let mut chosenIssuer : Option IdentifierIssuer := none
      -- 5.4 "For each permutation p of blank node list:"
      for p in permutations blankNodeList do
        tickPerm
        -- 5.4.1 "Create a copy of issuer, issuer copy." 5.4.2 "Create a string path."
        -- 5.4.3 "Create a recursion list"
        let mut issuerCopy := issuer
        let mut path : Str := []
        let mut recursionList : List Str := []
        let mut skip := false
        -- 5.4.4 "For each related in p:"
        for related in p do
          match st.canonicalIssuer.issued? related with
          | some c =>
            -- 5.4.4.1 "append the string _:, followed by the canonical identifier"
            path := path ++ str "_:" ++ c
          | none =>
            -- 5.4.4.2.1 "If issuer copy has not issued an identifier for related, append
            -- related to recursion list."
            if (issuerCopy.issued? related).isNone then
              recursionList := recursionList ++ [related]
            -- 5.4.4.2.2 "Use the Issue Identifier algorithm, passing issuer copy and the
            -- related, and append the string _:, followed by the result, to path."
            let (tid, ic) := issueIdentifier issuerCopy related
            issuerCopy := ic
            path := path ++ str "_:" ++ tid
          -- 5.4.4.3 early exit
          if shouldSkip P.lt chosenPath path && P.earlyExit then
            skip := true
            break
        if !skip then
          -- 5.4.5 "For each related in recursion list:"
          for related in recursionList do
            -- 5.4.5.1 recursive call with issuer copy
            let result ← hashNDegreeQuads P st depth related issuerCopy
            -- 5.4.5.2 "Use the Issue Identifier algorithm, passing issuer copy and related;
            -- append the string _:, followed by the result, to path."
            let (tid, ic) := issueIdentifier issuerCopy related
            issuerCopy := ic
            path := path ++ str "_:" ++ tid
            -- 5.4.5.3 "Append <, the hash in result, and > to path."
            path := path ++ [60] ++ result.1 ++ [62]
            -- 5.4.5.4 "Set issuer copy to the identifier issuer in result."
            issuerCopy := result.2
            -- 5.4.5.5 early exit
            if shouldSkip P.lt chosenPath path && P.earlyExit then
              skip := true
              break
        if !skip then
          -- 5.4.6 "If chosen path is empty or path is less than chosen path when considering
          -- code point order, set chosen path to path and chosen issuer to issuer copy."
          if chosenPath.isEmpty || P.lt path chosenPath then
            chosenPath := path
            chosenIssuer := some issuerCopy
      -- 5.5 "Append chosen path to data to hash."
      dataToHash := dataToHash ++ chosenPath
      -- 5.6 "Replace issuer, by reference, with chosen issuer."
      match chosenIssuer with
      | some ci => issuer := ci
      | none => pure ()
    -- 6 "Return issuer and the hash that results from passing data to hash through the hash
    -- algorithm."
    return (P.hash.digest dataToHash, issuer)

/-! ## §4.4 Canonicalization Algorithm -/

/-- §4.4.3 steps 1-2: "1. Create the canonicalization state. ... 2. For every quad Q in input
    dataset: 2.1 For each blank node that is a component of Q, add a reference to Q from the
    map entry for the blank node identifier identifier in the blank node to quads map,
    creating a new entry if necessary".  The input dataset is first read as a set
    (duplicates removed).  Map keys are in order of first appearance (Infra ordered map). -/
def initState (D : Dataset) : CanonicalizationState :=
  { blankNodeToQuads := D.toSet.foldl (fun m q => q.blankIds.foldl (fun m b => m.append b q) m) [],
    hashToBlankNodes := [],
    canonicalIssuer := .new (str "c14n") }

/-- §4.4.3 step 3: "For each key n in the blank node to quads map: 3.1 Create a hash, h[f](n),
    for n according to the Hash First Degree Quads algorithm. 3.2 Append n to the value
    associated to h[f](n) in hash to blank nodes map, creating a new entry if necessary." -/
def step3 (P : Params) (st : CanonicalizationState) : CanonicalizationState :=
  { st with hashToBlankNodes := (st.blankNodeToQuads.foldl
      (fun m (n, _) => m.append (hashFirstDegreeQuads P st n) n) st.hashToBlankNodes) }

/-- §4.4.3 step 4: "For each hash to identifier list map entry in hash to blank nodes map,
    code point ordered by hash: 4.1 If identifier list has more than one entry, continue to the
    next mapping. 4.2 Use the Issue Identifier algorithm, passing canonical issuer and the
    single blank node identifier, identifier in identifier list to issue a canonical
    replacement identifier for identifier. 4.3 Remove the map entry for hash from the hash to
    blank nodes map." -/
def step4 (P : Params) (st : CanonicalizationState) : CanonicalizationState :=
  (sortBy P.lt (·.1) st.hashToBlankNodes).foldl (fun st (hash, identifierList) =>
    match identifierList with
    | [identifier] =>
      { st with canonicalIssuer := (issueIdentifier st.canonicalIssuer identifier).2,
                hashToBlankNodes := st.hashToBlankNodes.erase hash }
    | _ => st) st

/-- §4.4.3 step 5: "For each hash to identifier list map entry in hash to blank nodes map, code
    point ordered by hash: 5.1 Create hash path list ... 5.2 For each blank node identifier n
    in identifier list: 5.2.1 If a canonical identifier has already been issued for n,
    continue to the next blank node identifier. 5.2.2 Create temporary issuer, an identifier
    issuer initialized with the prefix b. 5.2.3 Use the Issue Identifier algorithm, passing
    temporary issuer and n, to issue a new temporary blank node identifier b[n] to n. 5.2.4
    Run the Hash N-Degree Quads algorithm, passing the canonicalization state, n for
    identifier, and temporary issuer, appending the result to the hash path list. 5.3 For each
    result in the hash path list, code point ordered by the hash in result: 5.3.1 For each
    blank node identifier, existing identifier, that was issued a temporary identifier by
    identifier issuer in result, issue a canonical identifier, in the same order, using the
    Issue Identifier algorithm, passing canonical issuer and existing identifier."
    `depth` is the recursion fuel passed to `hashNDegreeQuads`.  Results with equal hashes
    keep their order in the hash path list (stable sort; see Observations). -/
def step5 (P : Params) (depth : Nat) (st0 : CanonicalizationState) : M CanonicalizationState := do
  let mut st := st0
  for (_, identifierList) in sortBy P.lt (·.1) st0.hashToBlankNodes do
    -- 5.1
    let mut hashPathList : List (Str × IdentifierIssuer) := []
    -- 5.2
    for n in identifierList do
      -- 5.2.1
      if (st.canonicalIssuer.issued? n).isSome then continue
      -- 5.2.2, 5.2.3
      let temporaryIssuer := (issueIdentifier (.new (str "b")) n).2
      -- 5.2.4
      let result ← hashNDegreeQuads P st depth n temporaryIssuer
      hashPathList := hashPathList ++ [result]
    -- 5.3
    for result in sortBy P.lt (·.1) hashPathList do
      -- 5.3.1
      for (existingIdentifier, _) in result.2.issuedIdentifiersMap do
        st := { st with canonicalIssuer :=
                  (issueIdentifier st.canonicalIssuer existingIdentifier).2 }
  return st

/-- The input blank node identifier map of §3.1: blank nodes are given by their identifiers,
    so the map relates each identifier to itself. -/
def inputBlankNodeIdentifierMap (st : CanonicalizationState) : OMap Str :=
  st.blankNodeToQuads.map fun (n, _) => (n, n)

/-- Initial budget: `maxCallsPerBlankNode × #blank nodes` calls (the §4.4.3 Note: "limits on
    the number of calls to 4.8 Hash N-Degree Quads based on the number of blank nodes in the
    hash to blank nodes map"), and `maxPermutations` permutations. -/
def initialBudget (P : Params) (st : CanonicalizationState) : Budget :=
  ⟨P.guard.maxCallsPerBlankNode * st.blankNodeToQuads.length, P.guard.maxPermutations⟩

/-- §4.4.3 steps 1-6: the canonicalized dataset, or an error raised by the poison guard.
    Step 6: "Add the issued identifiers map from the canonical issuer to the canonicalized
    dataset." -/
def canonicalizeDataset (P : Params) (D : Dataset) : Except CanonError CanonicalizedDataset := do
  let st1 := initState D
  let st3 := step3 P st1
  let st4 := step4 P st3
  let depth := st1.blankNodeToQuads.length + 1
  let (st5, _) ← (step5 P depth st4).run (initialBudget P st1)
  return { inputDataset := D.toSet,
           inputBlankNodeIdentifierMap := inputBlankNodeIdentifierMap st1,
           issuedIdentifiersMap := st5.canonicalIssuer.issuedIdentifiersMap }

/-! ## §5 Serialization -/

/-- §5 "When serializing quads in canonical n-quads form, components which are blank nodes MUST
    be serialized using the canonical label associated with each blank node from the issued
    identifiers map component of the canonicalized dataset."  A blank node without a canonical
    label (impossible after a successful run, checked on the examples by `allLabelled`) keeps
    its input identifier. -/
def canonicalLabel (C : CanonicalizedDataset) (b : Str) : Str :=
  (C.issuedIdentifiersMap.find? b).getD b

/-- Every blank node of the input has a canonical label. -/
def allLabelled (C : CanonicalizedDataset) : Bool :=
  C.inputBlankNodeIdentifierMap.all fun (b, _) => (C.issuedIdentifiersMap.find? b).isSome

/-- §5 "The serialized canonical form of a canonicalized dataset is an N-Quads document created
    by representing each quad from the canonicalized dataset in canonical n-quads form,
    sorting them into code point order, and concatenating them." -/
def serializedCanonicalForm (lt : Str → Str → Bool) (C : CanonicalizedDataset) : Str :=
  (sortBy lt id (C.inputDataset.map (quadNQ (canonicalLabel C)))).flatten

/-- §4.4.3 step 7: "Return the serialized canonical form of the canonicalized dataset." -/
def canonicalize (P : Params) (D : Dataset) : Except CanonError Str :=
  (canonicalizeDataset P D).map (serializedCanonicalForm P.lt)

/-- The canonical form as text (for reading results). -/
def canonicalizeText (P : Params) (D : Dataset) : Except CanonError String :=
  (canonicalize P D).map Str.toText

/-! ## Validation: the specification's own examples

  §1.3: examples use "BASE <http://example.com/>" and "PREFIX : <#>", so `:p` is
  `<http://example.com/#p>`. -/

def ex (s : String) : Term := .iri (str ("http://example.com/#" ++ s))
def bn (s : String) : Term := .blank (str s)
def tr (s p o : Term) : Quad := ⟨s, p, o, none⟩
def qd (s p o g : Term) : Quad := ⟨s, p, o, some g⟩
def lit (s : String) : Term := .literal (str s) xsdString none

/-- Examples 2, 4 and 8 ("Unique hashes"). -/
def dsUnique : Dataset :=
  [tr (ex "p") (ex "q") (bn "e0"), tr (ex "p") (ex "r") (bn "e1"),
   tr (bn "e0") (ex "s") (ex "u"), tr (bn "e1") (ex "t") (ex "u")]

/-- Examples 3, 5 and 7 ("Shared hashes"). -/
def dsShared : Dataset :=
  [tr (ex "p") (ex "q") (bn "e0"), tr (ex "p") (ex "q") (bn "e1"),
   tr (bn "e0") (ex "p") (bn "e2"), tr (bn "e1") (ex "p") (bn "e3"),
   tr (bn "e2") (ex "r") (bn "e3")]

/-- Example 4: "serialized to canonical n-quads form: '<http://example.com/#p>
    <http://example.com/#q> _:a .\n_:a <http://example.com/#s> <http://example.com/#u> .\n'"
    — the hash input for e0, exactly (independent of the hash algorithm); likewise for e1. -/
theorem example4_first_degree_input :
    hashFirstDegreeQuadsInput cpLt (initState dsUnique) (str "e0") =
      str "<http://example.com/#p> <http://example.com/#q> _:a .\n_:a <http://example.com/#s> <http://example.com/#u> .\n" ∧
    hashFirstDegreeQuadsInput cpLt (initState dsUnique) (str "e1") =
      str "<http://example.com/#p> <http://example.com/#r> _:a .\n_:a <http://example.com/#t> <http://example.com/#u> .\n" := by
  decide

/-- Table 1 / Table 4: the blank node to quads map (keys and their quads). -/
theorem table4_blank_node_to_quads :
    (initState dsShared).blankNodeToQuads =
      [(str "e0", [tr (ex "p") (ex "q") (bn "e0"), tr (bn "e0") (ex "p") (bn "e2")]),
       (str "e1", [tr (ex "p") (ex "q") (bn "e1"), tr (bn "e1") (ex "p") (bn "e3")]),
       (str "e2", [tr (bn "e0") (ex "p") (bn "e2"), tr (bn "e2") (ex "r") (bn "e3")]),
       (str "e3", [tr (bn "e1") (ex "p") (bn "e3"), tr (bn "e2") (ex "r") (bn "e3")])] := by
  decide

/-- Example 5: the (unsorted) nquads after replacing blank nodes: e0 ":p :q _:a . _:a :p _:z .",
    e2 "_:z :p _:a . _:a :r _:z .", e3 "_:z :p _:a . _:z :r _:a .", and "using reference node
    e1 results in the same quads". -/
theorem example5_first_degree_nquads :
    firstDegreeNQuads (initState dsShared) (str "e0") =
      [str "<http://example.com/#p> <http://example.com/#q> _:a .\n",
       str "_:a <http://example.com/#p> _:z .\n"] ∧
    firstDegreeNQuads (initState dsShared) (str "e1") =
      firstDegreeNQuads (initState dsShared) (str "e0") ∧
    firstDegreeNQuads (initState dsShared) (str "e2") =
      [str "_:z <http://example.com/#p> _:a .\n", str "_:a <http://example.com/#r> _:z .\n"] ∧
    firstDegreeNQuads (initState dsShared) (str "e3") =
      [str "_:z <http://example.com/#p> _:a .\n", str "_:z <http://example.com/#r> _:a .\n"] := by
  decide

/-- Example 5, for EVERY hash algorithm and every order: e0 and e1 share their first degree
    hash ("the hashes for e0 and e1 are shared", Table 5). -/
theorem example5_shared_for_every_hash (P : Params) :
    hashFirstDegreeQuads P (initState dsShared) (str "e0") =
      hashFirstDegreeQuads P (initState dsShared) (str "e1") := by
  unfold hashFirstDegreeQuads hashFirstDegreeQuadsInput
  rw [example5_first_degree_nquads.2.1]

/-- Table 6 / Table 10: after step 4, with the stand-in hash, e2 gets c14n0 and e3 gets c14n1
    (the same as with SHA-256: here the order of e2's and e3's hash inputs agrees with the
    order of their SHA-256 hashes, 15973d39… < 7e790a99…), and the entry for e0, e1 remains. -/
theorem table6_step4 :
    let st := step4 testParams (step3 testParams (initState dsShared))
    st.canonicalIssuer.issuedIdentifiersMap = [(str "e2", str "c14n0"), (str "e3", str "c14n1")] ∧
    (st.hashToBlankNodes.map (·.2)) = [[str "e0", str "e1"]] := by
  decide

/-- The state of Table 10 (used by Examples 6 and 7). -/
def stTable10 : CanonicalizationState := step4 testParams (step3 testParams (initState dsShared))

/-- Example 6: "Given the predicate :p, related blank node e2 (already assigned the canonical
    blank node identifier c14n0), an input is created as o<http://example.com/#p>_:c14n0". -/
theorem example6_related_input :
    hashRelatedBlankNodeInput testParams stTable10 (str "e2") (tr (bn "e0") (ex "p") (bn "e2"))
      ((issueIdentifier (.new (str "b")) (str "e0")).2) .o =
      str "o<http://example.com/#p>_:c14n0" := by decide

/-- Example 6, last sentence: "If such an identifier had not yet been established, it would
    instead use the results of the Hash First Degree Quads algorithm, without the leading _:"
    (in the initial state, before step 4). -/
theorem example6_related_input_unlabelled :
    hashRelatedBlankNodeInput testParams (initState dsShared) (str "e2")
      (tr (bn "e0") (ex "p") (bn "e2")) ((issueIdentifier (.new (str "b")) (str "e0")).2) .o =
      str "o<http://example.com/#p>" ++ hashFirstDegreeQuads testParams (initState dsShared) (str "e2") := by
  decide

/-- Example 7 (Table 14), structure of the result for e0: the data to hash is "the single
    related hash and the chosen path", i.e. hash("o<http://example.com/#p>_:c14n0") followed by
    "_:c14n0", and the temporary issuer is {e0: b0}.  With the identity stand-in the data to
    hash is visible directly. -/
theorem example7_ndegree_e0 :
    ((hashNDegreeQuads testParams stTable10 5 (str "e0")
        ((issueIdentifier (.new (str "b")) (str "e0")).2)).run ⟨10, 10⟩).toOption.map (·.1) =
      some (str "o<http://example.com/#p>_:c14n0_:c14n0",
           ⟨str "b", 1, [(str "e0", str "b0")]⟩) := by decide

/-- Example 7 (Tables 16-18), e1: related hash of "o<http://example.com/#p>_:c14n1", chosen path
    "_:c14n1", issuer {e1: b0}. -/
theorem example7_ndegree_e1 :
    ((hashNDegreeQuads testParams stTable10 5 (str "e1")
        ((issueIdentifier (.new (str "b")) (str "e1")).2)).run ⟨10, 10⟩).toOption.map (·.1) =
      some (str "o<http://example.com/#p>_:c14n1_:c14n1",
           ⟨str "b", 1, [(str "e1", str "b0")]⟩) := by decide

/-- Example 2 / step 6 result, exactly (with the stand-in the order of e0's and e1's hash
    inputs agrees with the order of their SHA-256 hashes 21d1dd5b… < 6fa0b9bd…, so the labels
    agree with the specification's). -/
theorem example2_canonical_form :
    (canonicalize testParams dsUnique).toOption = some (str
      "<http://example.com/#p> <http://example.com/#q> _:c14n0 .\n<http://example.com/#p> <http://example.com/#r> _:c14n1 .\n_:c14n0 <http://example.com/#s> <http://example.com/#u> .\n_:c14n1 <http://example.com/#t> <http://example.com/#u> .\n") := by
  decide +kernel

/-- Example 3 with the stand-in hash.  The specification (SHA-256) gives e1 ↦ c14n2,
    e0 ↦ c14n3 (Table 9); the stand-in orders the N-degree hashes of e0 and e1 the other way
    ("…_:c14n0_:c14n0" < "…_:c14n1_:c14n1"), so e0 ↦ c14n2, e1 ↦ c14n3.  The resulting
    serialization differs from the specification's only by swapping c14n2 and c14n3. -/
theorem example3_canonical_issuer :
    (canonicalizeDataset testParams dsShared).toOption.map (·.issuedIdentifiersMap) =
      some [(str "e2", str "c14n0"), (str "e3", str "c14n1"),
           (str "e0", str "c14n2"), (str "e1", str "c14n3")] := by decide

/-- Example 9 ("Duplicate Paths", §9.1). -/
def dsDupPaths : Dataset :=
  [tr (bn "e0") (ex "p1") (bn "e1"), tr (bn "e1") (ex "p2") (lit "Foo"),
   tr (bn "e2") (ex "p1") (bn "e3"), tr (bn "e3") (ex "p2") (lit "Foo")]

/-- Example 9: "For e0 ... uses the nquad _:a :p1 _:z ."; "For e1 ... uses the nquads
    _:z :p1 _:a . and _:a :p2 "Foo" ."; same for e2 and e3; and no hash is unique (Table 20,
    step 4 issues nothing). -/
theorem example9_first_degree :
    firstDegreeNQuads (initState dsDupPaths) (str "e0") =
      [str "_:a <http://example.com/#p1> _:z .\n"] ∧
    firstDegreeNQuads (initState dsDupPaths) (str "e1") =
      [str "_:z <http://example.com/#p1> _:a .\n", str "_:a <http://example.com/#p2> \"Foo\" .\n"] ∧
    firstDegreeNQuads (initState dsDupPaths) (str "e2") =
      firstDegreeNQuads (initState dsDupPaths) (str "e0") ∧
    firstDegreeNQuads (initState dsDupPaths) (str "e3") =
      firstDegreeNQuads (initState dsDupPaths) (str "e1") ∧
    (step4 testParams (step3 testParams (initState dsDupPaths))).canonicalIssuer.issuedIdentifiersMap = [] := by
  decide

/-- Example 9, Tables 23-24 (structure): Hash N-Degree Quads on e2 issues e2 ↦ b0, e3 ↦ b1 and
    its chosen path is "_:b1_:b1<r>" with r the recursive result for e3 ("Back in step
    5.4.5.4, the path and issuer copy are: _:b1_:b1<c484f98e…> and {e2: b0, e3: b1}"). -/
theorem example9_ndegree_issuer :
    let st := step4 testParams (step3 testParams (initState dsDupPaths))
    ((hashNDegreeQuads testParams st 5 (str "e2")
        ((issueIdentifier (.new (str "b")) (str "e2")).2)).run ⟨10, 10⟩).toOption.map (·.1.2) =
      some ⟨str "b", 2, [(str "e2", str "b0"), (str "e3", str "b1")]⟩ := by decide

/-- Example 9: final labels e0 c14n0, e1 c14n1, e2 c14n2, e3 c14n3 (as in the specification;
    e0 and e2 tie, see `example9_tie`). -/
theorem example9_canonical_issuer :
    (canonicalizeDataset testParams dsDupPaths).toOption.map (·.issuedIdentifiersMap) =
      some [(str "e0", str "c14n0"), (str "e1", str "c14n1"),
           (str "e2", str "c14n2"), (str "e3", str "c14n3")] := by decide +kernel

/-- Example 10 ("Dataset with Blank Node Named Graph", §9.3). -/
def dsNamedGraph : Dataset :=
  [tr (bn "e0") (ex "p1") (bn "e1"), tr (bn "e1") (ex "p2") (lit "Foo"),
   tr (bn "e1") (ex "p3") (bn "g0"), qd (bn "e0") (ex "p1") (bn "e1") (bn "g0"),
   qd (bn "e1") (ex "p2") (lit "Bar") (bn "g0")]

/-- Example 10: "For g0, the Hash First Degree Quads algorithm uses the nquads _:z :p3 _:a .,
    _:z :p1 _:z _:a ., and _:z :p2 "Bar" _:a ."; for e0 "_:a :p1 _:z . and _:a :p1 _:z _:z ."
    (graph names in blank node position are replaced like other blank nodes, unlike URGNA2012,
    Appendix C). -/
theorem example10_first_degree :
    firstDegreeNQuads (initState dsNamedGraph) (str "g0") =
      [str "_:z <http://example.com/#p3> _:a .\n", str "_:z <http://example.com/#p1> _:z _:a .\n",
       str "_:z <http://example.com/#p2> \"Bar\" _:a .\n"] ∧
    firstDegreeNQuads (initState dsNamedGraph) (str "e0") =
      [str "_:a <http://example.com/#p1> _:z .\n", str "_:a <http://example.com/#p1> _:z _:z .\n"] := by
  decide

/-- Example 10, Table 30: e0 c14n0, e1 c14n1, g0 c14n2, all in step 4 (as in the
    specification). -/
theorem example10_canonical_issuer :
    (canonicalizeDataset testParams dsNamedGraph).toOption.map (·.issuedIdentifiersMap) =
      some [(str "e0", str "c14n0"), (str "e1", str "c14n1"), (str "g0", str "c14n2")] := by
  decide

/-- Example 9.2 ("Double Circle"). -/
def dsDoubleCircle : Dataset :=
  [tr (bn "e0") (ex "next") (bn "e1"), tr (bn "e0") (ex "prev") (bn "e1"),
   tr (bn "e1") (ex "next") (bn "e0"), tr (bn "e1") (ex "prev") (bn "e0")]

/-- Double circle, the log of §4.8.3: "issuer: {e0: b0, e1: b1}" on leaving Hash N-Degree
    Quads for e0, and the chosen path has the shape "_:b1_:b1<…>" (hndq.5.5 log). -/
theorem double_circle_ndegree :
    let st := step4 testParams (step3 testParams (initState dsDoubleCircle))
    ((hashNDegreeQuads testParams st 5 (str "e0")
        ((issueIdentifier (.new (str "b")) (str "e0")).2)).run ⟨10, 10⟩).toOption.map (·.1.2) =
      some ⟨str "b", 2, [(str "e0", str "b0"), (str "e1", str "b1")]⟩ := by decide

/-! ## Validation: the poison guard (§4.4.3, §7.1) -/

/-- With a zero call budget, a dataset that needs Hash N-Degree Quads (the double circle) is
    rejected with an error ("raising suitable exceptions and terminating early"); one that does
    not need it (Example 2) is canonicalized as before. -/
theorem guard_fires :
    (canonicalize ⟨idHash, cpLt, ⟨0, 1000⟩, true⟩ dsDoubleCircle).toOption = none ∧
    (match canonicalize ⟨idHash, cpLt, ⟨0, 1000⟩, true⟩ dsDoubleCircle with
     | .error e => e == .tooManyCalls | .ok _ => false) = true ∧
    (match canonicalize ⟨idHash, cpLt, ⟨20, 0⟩, true⟩ dsDoubleCircle with
     | .error e => e == .tooManyPermutations | .ok _ => false) = true ∧
    (canonicalize ⟨idHash, cpLt, ⟨0, 0⟩, true⟩ dsUnique).toOption =
      (canonicalize testParams dsUnique).toOption := by
  decide +kernel

/-- The double circle succeeds with the default test limits, every blank node is labelled. -/
theorem double_circle_ok :
    ((canonicalizeDataset testParams dsDoubleCircle).toOption.map allLabelled) = some true := by
  decide +kernel

/-! ## Restating the earlier audit's headline finding (RDFMODEL-4) against this translation

  `Owl2Verify.SemWeb.RdfModel` (audit/semweb/rdf-model.md, RDFMODEL-4) shows with its own
  partial transcription that one dataset, given in two quad orders, gets two different
  canonical forms.  Here the same witness is run through this full translation. -/

/-- Conversion of the earlier module's quads (blank node `n` gets identifier "n<k>"). -/
def ofOldTerm : RdfModel.QT → Term
  | .iri s => .iri (str s)
  | .bn n => .blank (str "n" ++ natStr n)

def ofOld (q : RdfModel.Quad) : Quad :=
  ⟨ofOldTerm q.s, .iri (str q.p), ofOldTerm q.o, q.g.map ofOldTerm⟩

/-- The witness `_:n0 <x:p> _:n1 _:n2 . _:n1 <x:p> _:n0 _:n3 . _:n2 <x:p> _:n3 .` in two orders. -/
def witness1 : Dataset := RdfModel.dsC.map ofOld
def witness2 : Dataset := RdfModel.dsC'.map ofOld

theorem witness_same_set : witness1.all (witness2.contains ·) ∧ witness2.all (witness1.contains ·) := by
  decide

/-- **RDFMODEL-4 reproduced by the full translation** (stand-in hash, stable tie order): the
    two orders of one dataset get two different serialized canonical forms, and these are
    exactly the two forms the earlier module computed. -/
theorem rdfmodel4_reproduced :
    (canonicalize testParams witness1).toOption = some (RdfModel.canonicalize id false RdfModel.dsC) ∧
    (canonicalize testParams witness2).toOption = some (RdfModel.canonicalize id false RdfModel.dsC') ∧
    RdfModel.canonicalize id false RdfModel.dsC ≠ RdfModel.canonicalize id false RdfModel.dsC' := by
  decide +kernel

/-- The cause, in this translation: n0 and n1 get the same N-degree hash (step 5.2), so step 5.3
    orders their results by input order only. -/
theorem rdfmodel4_ndegree_tie :
    let st := step4 testParams (step3 testParams (initState witness1))
    ((hashNDegreeQuads testParams st 5 (str "n0")
        ((issueIdentifier (.new (str "b")) (str "n0")).2)).run ⟨10, 10⟩).toOption.map (·.1.1) =
    ((hashNDegreeQuads testParams st 5 (str "n1")
        ((issueIdentifier (.new (str "b")) (str "n1")).2)).run ⟨10, 10⟩).toOption.map (·.1.1) := by
  decide +kernel

/-! ## Validation for EVERY hash algorithm, order and guard: Examples 6 and 7

  The state of Table 10 is given directly (e2 ↦ c14n0, e3 ↦ c14n1), so that it does not depend
  on the hash algorithm; the results below then hold for an arbitrary hash function `H`, an
  arbitrary order `lt` and any non-exhausted budget, by evaluation (`rfl`) with `H` and `lt`
  left symbolic. -/

/-- Table 10 as a state: "Established canonical identifiers from canonical issuer". -/
def stTable10Given : CanonicalizationState :=
  { initState dsShared with
    canonicalIssuer := ⟨str "c14n", 2, [(str "e2", str "c14n0"), (str "e3", str "c14n1")]⟩ }

/-- Example 6 for every parameter choice: the input "o<http://example.com/#p>_:c14n0". -/
theorem example6_every_params (P : Params) (I : IdentifierIssuer) (hI : I.issued? (str "e2") = none) :
    hashRelatedBlankNodeInput P stTable10Given (str "e2") (tr (bn "e0") (ex "p") (bn "e2")) I .o =
      str "o<http://example.com/#p>_:c14n0" := by
  unfold hashRelatedBlankNodeInput
  rw [hI]
  rfl

/-- Example 7 (Table 14) for every hash algorithm `H`, order `lt` and guard: Hash N-Degree
    Quads on e0 with temporary issuer {e0: b0} returns
    hash(hash("o<http://example.com/#p>_:c14n0") ++ "_:c14n0") — "The string data to hash is
    composed of the single related hash and the chosen path" — and the issuer {e0: b0}. -/
theorem example7_e0_every_hash (H : HashAlgorithm) (lt : Str → Str → Bool) (g : Guard) (ee : Bool)
    (b : Budget) (hb : b.calls ≠ 0) (hp : b.perms ≠ 0) :
    ((hashNDegreeQuads ⟨H, lt, g, ee⟩ stTable10Given 5 (str "e0")
        ((issueIdentifier (.new (str "b")) (str "e0")).2)).run b).toOption.map (·.1) =
      some (H.digest (H.digest (str "o<http://example.com/#p>_:c14n0") ++ str "_:c14n0"),
            (issueIdentifier (.new (str "b")) (str "e0")).2) := by
  obtain ⟨c, p⟩ := b
  cases c with
  | zero => exact absurd rfl hb
  | succ c => cases p with
    | zero => exact absurd rfl hp
    | succ p => rfl

/-- Example 7 (Tables 16-18), e1, for every hash algorithm, order and guard:
    hash(hash("o<http://example.com/#p>_:c14n1") ++ "_:c14n1"), issuer {e1: b0}. -/
theorem example7_e1_every_hash (H : HashAlgorithm) (lt : Str → Str → Bool) (g : Guard) (ee : Bool)
    (b : Budget) (hb : b.calls ≠ 0) (hp : b.perms ≠ 0) :
    ((hashNDegreeQuads ⟨H, lt, g, ee⟩ stTable10Given 5 (str "e1")
        ((issueIdentifier (.new (str "b")) (str "e1")).2)).run b).toOption.map (·.1) =
      some (H.digest (H.digest (str "o<http://example.com/#p>_:c14n1") ++ str "_:c14n1"),
            (issueIdentifier (.new (str "b")) (str "e1")).2) := by
  obtain ⟨c, p⟩ := b
  cases c with
  | zero => exact absurd rfl hb
  | succ c => cases p with
    | zero => exact absurd rfl hp
    | succ p => rfl

/-! ## Validation: early exits do not change results on the examples

  §4.8.3 steps 5.4.4.3 and 5.4.5.5 are presented as optimisations ("If path is already longer
  than the prospective chosen path, we can terminate this iteration early").  On every example
  of this file, running with and without them gives the same canonicalized dataset. -/

def noEarlyExit : Params := { testParams with earlyExit := false }

theorem early_exit_irrelevant :
    [dsUnique, dsShared, dsDupPaths, dsNamedGraph, dsDoubleCircle, witness1, witness2].all
      (fun D => (canonicalizeDataset testParams D).toOption.map (·.issuedIdentifiersMap) ==
                (canonicalizeDataset noEarlyExit D).toOption.map (·.issuedIdentifiersMap)) = true := by
  decide +kernel

/-! ## Validation against the official test suite (sample)

  The inputs and expected outputs below are transcribed from the RDFC-1.0 test suite
  (https://w3c.github.io/rdf-canon/tests/, files rdfc10/testNNN-in.nq and
  testNNN-rdfc10.nq) by a converter (N-Quads parsing is not part of this translation).
  The official outputs are computed with SHA-256; the checks below use the stand-in hash, so
  they are of two kinds:
  * exact equality, where the output does not depend on the order of distinct hashes (no or
    one blank node, or symmetric blank nodes), including the escaping test 060;
  * equality up to a renaming of the canonical labels c14n0 … c14n(k-1) (`equalUpToLabels`),
    where it does.  This checks the serialization and that the canonical labels form a
    bijection consistent with the official one up to order; it does NOT check that the
    labels come in the official order (that needs SHA-256). -/

/-- Rename the blank nodes of a dataset. -/
def relabelTerm (f : Str → Str) : Term → Term
  | .blank b => .blank (f b)
  | t => t

def relabelDataset (f : Str → Str) (D : Dataset) : Dataset :=
  D.map fun q => ⟨relabelTerm f q.subject, relabelTerm f q.predicate, relabelTerm f q.object,
                  q.graphName.map (relabelTerm f)⟩

/-- `ours` equals the official canonical dataset `official` (blank nodes labelled c14n0, …),
    serialized, after some permutation of its first `k` canonical labels. -/
def equalUpToLabels (ours : Str) (official : Dataset) (k : Nat) : Bool :=
  (permutations (List.range k)).any fun π =>
    let ren : OMap Str := (List.range k).map fun i =>
      (str "c14n" ++ natStr i, str "c14n" ++ natStr (π.getD i i))
    (sortBy cpLt id ((relabelDataset (fun b => (ren.find? b).getD b) official).map
      (quadNQ id))).flatten == ours

/-- Test suite, test002: input. -/
def test002in : Dataset :=
  [⟨(.iri (str "http://example.org/test#example1")), (.iri (str "http://example.org/vocab#p")), (.iri (str "http://example.org/test#example2")), none⟩]

/-- Test suite, test002: expected output (official, SHA-256). -/
def test002out : Str :=
  str "<http://example.org/test#example1> <http://example.org/vocab#p> <http://example.org/test#example2> .\n"

/-- Test suite, test003: input. -/
def test003in : Dataset :=
  [⟨(.blank (str "e0")), (.iri (str "http://www.w3.org/1999/02/22-rdf-syntax-ns#type")), (.iri (str "http://example.org/vocab#Foo")), none⟩]

/-- Test suite, test003: expected output (official, SHA-256). -/
def test003out : Str :=
  str "_:c14n0 <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/vocab#Foo> .\n"

/-- Test suite, test005: input. -/
def test005in : Dataset :=
  [⟨(.iri (str "http://example.org/test#example")), (.iri (str "http://www.w3.org/1999/02/22-rdf-syntax-ns#type")), (.iri (str "http://example.org/vocab#Foo")), none⟩,
   ⟨(.iri (str "http://example.org/test#example")), (.iri (str "http://example.org/vocab#embed")), (.blank (str "e0")), none⟩,
   ⟨(.blank (str "e0")), (.iri (str "http://www.w3.org/1999/02/22-rdf-syntax-ns#type")), (.iri (str "http://example.org/vocab#Bar")), none⟩]

/-- Test suite, test005: expected output (official, SHA-256). -/
def test005out : Str :=
  str "<http://example.org/test#example> <http://example.org/vocab#embed> _:c14n0 .\n<http://example.org/test#example> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/vocab#Foo> .\n_:c14n0 <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/vocab#Bar> .\n"

/-- Test suite, test017: input. -/
def test017in : Dataset :=
  [⟨(.iri (str "http://example.org/test")), (.iri (str "http://example.org/vocab#A")), (.blank (str "e0")), none⟩,
   ⟨(.iri (str "http://example.org/test")), (.iri (str "http://example.org/vocab#B")), (.blank (str "e0")), none⟩]

/-- Test suite, test017: expected output (official, SHA-256). -/
def test017out : Str :=
  str "<http://example.org/test> <http://example.org/vocab#A> _:c14n0 .\n<http://example.org/test> <http://example.org/vocab#B> _:c14n0 .\n"

/-- Test suite, test021: input. -/
def test021in : Dataset :=
  [⟨(.blank (str "e0")), (.iri (str "http://example.org/vocab#next")), (.blank (str "e1")), none⟩,
   ⟨(.blank (str "e1")), (.iri (str "http://example.org/vocab#next")), (.blank (str "e0")), none⟩]

/-- Test suite, test021: expected output (official, SHA-256). -/
def test021out : Str :=
  str "_:c14n0 <http://example.org/vocab#next> _:c14n1 .\n_:c14n1 <http://example.org/vocab#next> _:c14n0 .\n"

/-- Test suite, test022: input. -/
def test022in : Dataset :=
  [⟨(.blank (str "e0")), (.iri (str "http://example.org/vocab#next")), (.blank (str "e1")), none⟩,
   ⟨(.blank (str "e0")), (.iri (str "http://example.org/vocab#prev")), (.blank (str "e1")), none⟩,
   ⟨(.blank (str "e1")), (.iri (str "http://example.org/vocab#next")), (.blank (str "e0")), none⟩,
   ⟨(.blank (str "e1")), (.iri (str "http://example.org/vocab#prev")), (.blank (str "e0")), none⟩]

/-- Test suite, test022: expected output (official, SHA-256). -/
def test022out : Str :=
  str "_:c14n0 <http://example.org/vocab#next> _:c14n1 .\n_:c14n0 <http://example.org/vocab#prev> _:c14n1 .\n_:c14n1 <http://example.org/vocab#next> _:c14n0 .\n_:c14n1 <http://example.org/vocab#prev> _:c14n0 .\n"

/-- Test suite, test043: input. -/
def test043in : Dataset :=
  [⟨(.iri (str "http://example.org/test")), (.iri (str "http://example.org/vocab#test")), (.literal (str "test") rdfLangString (some (str "en"))), none⟩]

/-- Test suite, test043: expected output (official, SHA-256). -/
def test043out : Str :=
  [60, 104, 116, 116, 112, 58, 47, 47, 101, 120, 97, 109, 112, 108, 101, 46, 111, 114, 103, 47, 116, 101, 115, 116, 62, 32, 60, 104, 116, 116, 112, 58, 47, 47, 101, 120, 97, 109, 112, 108, 101, 46, 111, 114, 103, 47, 118, 111, 99, 97, 98, 35, 116, 101, 115, 116, 62, 32, 34, 116, 101, 115, 116, 34, 64, 101, 110, 32, 46, 10]

/-- Test suite, test060: input. -/
def test060in : Dataset :=
  [⟨(.iri [117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 48, 58, 115, 8304, 49]), (.iri [117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 112, 8304]), (.iri [117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 111, 8304]), some (.iri [117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 103, 8304])⟩,
   ⟨(.iri [117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 48, 58, 115, 8304, 50]), (.iri [117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 112, 8304]), (.iri [117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 111, 8304]), some (.iri [117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 103, 8304])⟩,
   ⟨(.iri (str "urn:ex:s:001")), (.iri (str "urn:ex:000:empty")), (.literal (str "") xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:001")), (.iri (str "urn:ex:001:simple")), (.literal (str "simple") xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:001")), (.iri (str "urn:ex:002:quote")), (.literal [34] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:001")), (.iri (str "urn:ex:003:backslash")), (.literal [92] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:001")), (.iri (str "urn:ex:004:nl")), (.literal [10] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:001")), (.iri (str "urn:ex:005:cr")), (.literal [13] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:001")), (.iri (str "urn:ex:006:all")), (.literal [34, 92, 10, 13] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:001")), (.iri (str "urn:ex:007:uchar")), (.literal [34, 92] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:001")), (.iri (str "urn:ex:008:echar")), (.literal [9, 8, 10, 13, 12, 34, 39, 92] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:001")), (.iri (str "urn:ex:009")), (.literal [92, 117, 48, 48, 51, 57] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:001")), (.iri (str "urn:ex:010")), (.literal [92, 110] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:001")), (.iri (str "urn:ex:011")), (.literal [92, 92] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:001")), (.iri (str "urn:ex:012")), (.literal [34, 34] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:001")), (.iri (str "urn:ex:013")), (.literal [92, 92, 92] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:001")), (.iri (str "urn:ex:014")), (.literal [34, 34, 34] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:001")), (.iri (str "urn:ex:015")), (.literal [8734] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:001")), (.iri (str "urn:ex:016")), (.literal [8734] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:001")), (.iri (str "urn:ex:017")), (.iri (str "urn:ex:ex")), none⟩,
   ⟨(.iri (str "urn:ex:s:001")), (.iri (str "urn:ex:018")), (.iri [117, 114, 110, 58, 101, 120, 58, 8734]), none⟩,
   ⟨(.iri (str "urn:ex:s:001")), (.iri (str "urn:ex:019")), (.iri (str "urn:ex:+")), none⟩,
   ⟨(.iri (str "urn:ex:s:003")), (.iri (str "urn:ex:020")), (.iri [117, 114, 110, 58, 101, 120, 58, 160]), none⟩,
   ⟨(.iri (str "urn:ex:s:003")), (.iri (str "urn:ex:021")), (.literal [62976] [117, 114, 110, 58, 101, 120, 58, 8003] none), none⟩,
   ⟨(.iri (str "urn:ex:s:003")), (.iri (str "urn:ex:022")), (.literal (str "d") (str "urn:ex:dt") none), none⟩,
   ⟨(.iri (str "urn:ex:s:003")), (.iri (str "urn:ex:023")), (.literal (str "d") (str "urn:ex:d") none), none⟩,
   ⟨(.iri (str "urn:ex:s:004")), (.iri (str "urn:ex:024")), (.literal [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:004")), (.iri (str "urn:ex:025")), (.literal [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:004")), (.iri (str "urn:ex:026")), (.literal [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:004")), (.iri (str "urn:ex:027")), (.literal (str "0123456789:;<=>?") xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:004")), (.iri (str "urn:ex:028")), (.literal (str "@ABCDEFGHIJKLMNO") xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:004")), (.iri (str "urn:ex:029")), (.literal [80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:004")), (.iri (str "urn:ex:030")), (.literal (str "`abcdefghijklmno") xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:004")), (.iri (str "urn:ex:031")), (.literal [112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:004")), (.iri (str "urn:ex:032")), (.literal [128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:004")), (.iri (str "urn:ex:033")), (.literal [127747] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:004")), (.iri (str "urn:ex:034")), (.literal [127747] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:005")), (.iri (str "urn:ex:035")), (.iri [117, 114, 110, 58, 101, 120, 58, 127747]), none⟩,
   ⟨(.iri (str "urn:ex:s:006")), (.iri (str "urn:ex:036")), (.literal (str "o") xsdString none), some (.iri [117, 114, 110, 58, 101, 120, 58, 8734])⟩,
   ⟨(.iri (str "urn:ex:s:006")), (.iri (str "urn:ex:037")), (.literal (str "o") xsdString none), some (.iri [117, 114, 110, 58, 101, 120, 58, 8734])⟩,
   ⟨(.iri (str "urn:ex:s:006")), (.iri (str "urn:ex:038")), (.literal (str "o") xsdString none), some (.iri [117, 114, 110, 58, 101, 120, 58, 8734])⟩,
   ⟨(.iri (str "urn:ex:s:006")), (.iri (str "urn:ex:039")), (.literal [9, 32, 60, 62, 34, 123, 125, 124, 94, 96, 92] xsdString none), none⟩,
   ⟨(.iri (str "urn:ex:s:007")), (.iri (str "urn:ex:040")), (.literal [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] xsdString none), none⟩]

/-- Test suite, test060: expected output (official, SHA-256). -/
def test060out : Str :=
  [60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 48, 58, 115, 8304, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 112, 8304, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 111, 8304, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 103, 8304, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 48, 58, 115, 8304, 50, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 112, 8304, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 111, 8304, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 103, 8304, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 101, 109, 112, 116, 121, 62, 32, 34, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 49, 58, 115, 105, 109, 112, 108, 101, 62, 32, 34, 115, 105, 109, 112, 108, 101, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 50, 58, 113, 117, 111, 116, 101, 62, 32, 34, 92, 34, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 51, 58, 98, 97, 99, 107, 115, 108, 97, 115, 104, 62, 32, 34, 92, 92, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 52, 58, 110, 108, 62, 32, 34, 92, 110, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 53, 58, 99, 114, 62, 32, 34, 92, 114, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 54, 58, 97, 108, 108, 62, 32, 34, 92, 34, 92, 92, 92, 110, 92, 114, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 55, 58, 117, 99, 104, 97, 114, 62, 32, 34, 92, 34, 92, 92, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 56, 58, 101, 99, 104, 97, 114, 62, 32, 34, 92, 116, 92, 98, 92, 110, 92, 114, 92, 102, 92, 34, 39, 92, 92, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 57, 62, 32, 34, 92, 92, 117, 48, 48, 51, 57, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 49, 48, 62, 32, 34, 92, 92, 110, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 49, 49, 62, 32, 34, 92, 92, 92, 92, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 49, 50, 62, 32, 34, 92, 34, 92, 34, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 49, 51, 62, 32, 34, 92, 92, 92, 92, 92, 92, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 49, 52, 62, 32, 34, 92, 34, 92, 34, 92, 34, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 49, 53, 62, 32, 34, 8734, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 49, 54, 62, 32, 34, 8734, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 49, 55, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 101, 120, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 49, 56, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 8734, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 49, 57, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 43, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 51, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 50, 48, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 160, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 51, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 50, 49, 62, 32, 34, 62976, 34, 94, 94, 60, 117, 114, 110, 58, 101, 120, 58, 8003, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 51, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 50, 50, 62, 32, 34, 100, 34, 94, 94, 60, 117, 114, 110, 58, 101, 120, 58, 100, 116, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 51, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 50, 51, 62, 32, 34, 100, 34, 94, 94, 60, 117, 114, 110, 58, 101, 120, 58, 100, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 50, 52, 62, 32, 34, 92, 117, 48, 48, 48, 48, 92, 117, 48, 48, 48, 49, 92, 117, 48, 48, 48, 50, 92, 117, 48, 48, 48, 51, 92, 117, 48, 48, 48, 52, 92, 117, 48, 48, 48, 53, 92, 117, 48, 48, 48, 54, 92, 117, 48, 48, 48, 55, 92, 98, 92, 116, 92, 110, 92, 117, 48, 48, 48, 66, 92, 102, 92, 114, 92, 117, 48, 48, 48, 69, 92, 117, 48, 48, 48, 70, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 50, 53, 62, 32, 34, 92, 117, 48, 48, 49, 48, 92, 117, 48, 48, 49, 49, 92, 117, 48, 48, 49, 50, 92, 117, 48, 48, 49, 51, 92, 117, 48, 48, 49, 52, 92, 117, 48, 48, 49, 53, 92, 117, 48, 48, 49, 54, 92, 117, 48, 48, 49, 55, 92, 117, 48, 48, 49, 56, 92, 117, 48, 48, 49, 57, 92, 117, 48, 48, 49, 65, 92, 117, 48, 48, 49, 66, 92, 117, 48, 48, 49, 67, 92, 117, 48, 48, 49, 68, 92, 117, 48, 48, 49, 69, 92, 117, 48, 48, 49, 70, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 50, 54, 62, 32, 34, 32, 33, 92, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 50, 55, 62, 32, 34, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 50, 56, 62, 32, 34, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 50, 57, 62, 32, 34, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 92, 93, 94, 95, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 51, 48, 62, 32, 34, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 51, 49, 62, 32, 34, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 92, 117, 48, 48, 55, 70, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 51, 50, 62, 32, 34, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 51, 51, 62, 32, 34, 127747, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 51, 52, 62, 32, 34, 127747, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 53, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 51, 53, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 127747, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 54, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 51, 54, 62, 32, 34, 111, 34, 32, 60, 117, 114, 110, 58, 101, 120, 58, 8734, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 54, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 51, 55, 62, 32, 34, 111, 34, 32, 60, 117, 114, 110, 58, 101, 120, 58, 8734, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 54, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 51, 56, 62, 32, 34, 111, 34, 32, 60, 117, 114, 110, 58, 101, 120, 58, 8734, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 54, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 51, 57, 62, 32, 34, 92, 116, 32, 60, 62, 92, 34, 123, 125, 124, 94, 96, 92, 92, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 55, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 52, 48, 62, 32, 34, 92, 117, 48, 48, 48, 48, 92, 117, 48, 48, 48, 49, 92, 117, 48, 48, 48, 50, 92, 117, 48, 48, 48, 51, 92, 117, 48, 48, 48, 52, 92, 117, 48, 48, 48, 53, 92, 117, 48, 48, 48, 54, 92, 117, 48, 48, 48, 55, 92, 98, 92, 116, 92, 110, 92, 117, 48, 48, 48, 66, 92, 102, 92, 114, 92, 117, 48, 48, 48, 69, 92, 117, 48, 48, 48, 70, 34, 32, 46, 10]

/-- Test suite, test062: input. -/
def test062in : Dataset :=
  [⟨(.iri (str "http://example.com")), (.iri (str "http://example.com/label")), (.literal (str "test") (str "http://example.com/t1") none), none⟩,
   ⟨(.iri (str "http://example.com")), (.iri (str "http://example.com/label")), (.literal (str "test") (str "http://example.com/t2") none), none⟩]

/-- Test suite, test062: expected output (official, SHA-256). -/
def test062out : Str :=
  [60, 104, 116, 116, 112, 58, 47, 47, 101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109, 62, 32, 60, 104, 116, 116, 112, 58, 47, 47, 101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109, 47, 108, 97, 98, 101, 108, 62, 32, 34, 116, 101, 115, 116, 34, 94, 94, 60, 104, 116, 116, 112, 58, 47, 47, 101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109, 47, 116, 49, 62, 32, 46, 10, 60, 104, 116, 116, 112, 58, 47, 47, 101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109, 62, 32, 60, 104, 116, 116, 112, 58, 47, 47, 101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109, 47, 108, 97, 98, 101, 108, 62, 32, 34, 116, 101, 115, 116, 34, 94, 94, 60, 104, 116, 116, 112, 58, 47, 47, 101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109, 47, 116, 50, 62, 32, 46, 10]

/-- Test suite, test020: input. -/
def test020in : Dataset :=
  [⟨(.iri (str "http://example.org/vocab#test")), (.iri (str "http://example.org/vocab#A")), (.blank (str "e0")), none⟩,
   ⟨(.iri (str "http://example.org/vocab#test")), (.iri (str "http://example.org/vocab#B")), (.blank (str "e1")), none⟩,
   ⟨(.blank (str "e0")), (.iri (str "http://example.org/vocab#next")), (.blank (str "e2")), none⟩,
   ⟨(.blank (str "e1")), (.iri (str "http://example.org/vocab#next")), (.blank (str "e2")), none⟩]

/-- Test suite, test020: expected output (official, SHA-256), as a dataset. -/
def test020outD : Dataset :=
  [⟨(.iri (str "http://example.org/vocab#test")), (.iri (str "http://example.org/vocab#A")), (.blank (str "c14n2")), none⟩,
   ⟨(.iri (str "http://example.org/vocab#test")), (.iri (str "http://example.org/vocab#B")), (.blank (str "c14n0")), none⟩,
   ⟨(.blank (str "c14n0")), (.iri (str "http://example.org/vocab#next")), (.blank (str "c14n1")), none⟩,
   ⟨(.blank (str "c14n2")), (.iri (str "http://example.org/vocab#next")), (.blank (str "c14n1")), none⟩]

/-- Test suite, test024: input. -/
def test024in : Dataset :=
  [⟨(.blank (str "e0")), (.iri (str "http://example.org/vocab#next")), (.blank (str "e1")), none⟩,
   ⟨(.blank (str "e0")), (.iri (str "http://example.org/vocab#prev")), (.blank (str "e2")), none⟩,
   ⟨(.blank (str "e1")), (.iri (str "http://example.org/vocab#next")), (.blank (str "e2")), none⟩,
   ⟨(.blank (str "e1")), (.iri (str "http://example.org/vocab#prev")), (.blank (str "e0")), none⟩,
   ⟨(.blank (str "e2")), (.iri (str "http://example.org/vocab#next")), (.blank (str "e0")), none⟩,
   ⟨(.blank (str "e2")), (.iri (str "http://example.org/vocab#prev")), (.blank (str "e1")), none⟩]

/-- Test suite, test024: expected output (official, SHA-256), as a dataset. -/
def test024outD : Dataset :=
  [⟨(.blank (str "c14n0")), (.iri (str "http://example.org/vocab#next")), (.blank (str "c14n2")), none⟩,
   ⟨(.blank (str "c14n0")), (.iri (str "http://example.org/vocab#prev")), (.blank (str "c14n1")), none⟩,
   ⟨(.blank (str "c14n1")), (.iri (str "http://example.org/vocab#next")), (.blank (str "c14n0")), none⟩,
   ⟨(.blank (str "c14n1")), (.iri (str "http://example.org/vocab#prev")), (.blank (str "c14n2")), none⟩,
   ⟨(.blank (str "c14n2")), (.iri (str "http://example.org/vocab#next")), (.blank (str "c14n1")), none⟩,
   ⟨(.blank (str "c14n2")), (.iri (str "http://example.org/vocab#prev")), (.blank (str "c14n0")), none⟩]

/-- Test suite, test063: input. -/
def test063in : Dataset :=
  [⟨(.iri (str "http://example.org/vocab#test")), (.iri (str "http://example.org/vocab#A")), (.blank (str "b0")), none⟩,
   ⟨(.iri (str "http://example.org/vocab#test")), (.iri (str "http://example.org/vocab#B")), (.blank (str "b1")), none⟩,
   ⟨(.blank (str "b0")), (.iri (str "http://example.org/vocab#next")), (.blank (str "b2")), none⟩,
   ⟨(.blank (str "b1")), (.iri (str "http://example.org/vocab#next")), (.blank (str "b2")), none⟩]

/-- Test suite, test063: expected output (official, SHA-256), as a dataset. -/
def test063outD : Dataset :=
  [⟨(.iri (str "http://example.org/vocab#test")), (.iri (str "http://example.org/vocab#A")), (.blank (str "c14n2")), none⟩,
   ⟨(.iri (str "http://example.org/vocab#test")), (.iri (str "http://example.org/vocab#B")), (.blank (str "c14n0")), none⟩,
   ⟨(.blank (str "c14n0")), (.iri (str "http://example.org/vocab#next")), (.blank (str "c14n1")), none⟩,
   ⟨(.blank (str "c14n2")), (.iri (str "http://example.org/vocab#next")), (.blank (str "c14n1")), none⟩]

/-- Test suite, test074: input. -/
def test074in : Dataset :=
  [⟨(.blank (str "e0")), (.iri (str "http:/example.com/p")), (.blank (str "e0")), none⟩,
   ⟨(.blank (str "e0")), (.iri (str "http:/example.com/p")), (.blank (str "e1")), none⟩,
   ⟨(.blank (str "e0")), (.iri (str "http:/example.com/p")), (.blank (str "e2")), none⟩,
   ⟨(.blank (str "e0")), (.iri (str "http:/example.com/p")), (.blank (str "e3")), none⟩,
   ⟨(.blank (str "e0")), (.iri (str "http:/example.com/p")), (.blank (str "e4")), none⟩,
   ⟨(.blank (str "e0")), (.iri (str "http:/example.com/p")), (.blank (str "e5")), none⟩,
   ⟨(.blank (str "e0")), (.iri (str "http:/example.com/p")), (.blank (str "e6")), none⟩,
   ⟨(.blank (str "e0")), (.iri (str "http:/example.com/p")), (.blank (str "e7")), none⟩,
   ⟨(.blank (str "e0")), (.iri (str "http:/example.com/p")), (.blank (str "e8")), none⟩,
   ⟨(.blank (str "e0")), (.iri (str "http:/example.com/p")), (.blank (str "e9")), none⟩,
   ⟨(.blank (str "e1")), (.iri (str "http:/example.com/p")), (.blank (str "e0")), none⟩,
   ⟨(.blank (str "e1")), (.iri (str "http:/example.com/p")), (.blank (str "e1")), none⟩,
   ⟨(.blank (str "e1")), (.iri (str "http:/example.com/p")), (.blank (str "e2")), none⟩,
   ⟨(.blank (str "e1")), (.iri (str "http:/example.com/p")), (.blank (str "e3")), none⟩,
   ⟨(.blank (str "e1")), (.iri (str "http:/example.com/p")), (.blank (str "e4")), none⟩,
   ⟨(.blank (str "e1")), (.iri (str "http:/example.com/p")), (.blank (str "e5")), none⟩,
   ⟨(.blank (str "e1")), (.iri (str "http:/example.com/p")), (.blank (str "e6")), none⟩,
   ⟨(.blank (str "e1")), (.iri (str "http:/example.com/p")), (.blank (str "e7")), none⟩,
   ⟨(.blank (str "e1")), (.iri (str "http:/example.com/p")), (.blank (str "e8")), none⟩,
   ⟨(.blank (str "e1")), (.iri (str "http:/example.com/p")), (.blank (str "e9")), none⟩,
   ⟨(.blank (str "e2")), (.iri (str "http:/example.com/p")), (.blank (str "e0")), none⟩,
   ⟨(.blank (str "e2")), (.iri (str "http:/example.com/p")), (.blank (str "e1")), none⟩,
   ⟨(.blank (str "e2")), (.iri (str "http:/example.com/p")), (.blank (str "e2")), none⟩,
   ⟨(.blank (str "e2")), (.iri (str "http:/example.com/p")), (.blank (str "e3")), none⟩,
   ⟨(.blank (str "e2")), (.iri (str "http:/example.com/p")), (.blank (str "e4")), none⟩,
   ⟨(.blank (str "e2")), (.iri (str "http:/example.com/p")), (.blank (str "e5")), none⟩,
   ⟨(.blank (str "e2")), (.iri (str "http:/example.com/p")), (.blank (str "e6")), none⟩,
   ⟨(.blank (str "e2")), (.iri (str "http:/example.com/p")), (.blank (str "e7")), none⟩,
   ⟨(.blank (str "e2")), (.iri (str "http:/example.com/p")), (.blank (str "e8")), none⟩,
   ⟨(.blank (str "e2")), (.iri (str "http:/example.com/p")), (.blank (str "e9")), none⟩,
   ⟨(.blank (str "e3")), (.iri (str "http:/example.com/p")), (.blank (str "e0")), none⟩,
   ⟨(.blank (str "e3")), (.iri (str "http:/example.com/p")), (.blank (str "e1")), none⟩,
   ⟨(.blank (str "e3")), (.iri (str "http:/example.com/p")), (.blank (str "e2")), none⟩,
   ⟨(.blank (str "e3")), (.iri (str "http:/example.com/p")), (.blank (str "e3")), none⟩,
   ⟨(.blank (str "e3")), (.iri (str "http:/example.com/p")), (.blank (str "e4")), none⟩,
   ⟨(.blank (str "e3")), (.iri (str "http:/example.com/p")), (.blank (str "e5")), none⟩,
   ⟨(.blank (str "e3")), (.iri (str "http:/example.com/p")), (.blank (str "e6")), none⟩,
   ⟨(.blank (str "e3")), (.iri (str "http:/example.com/p")), (.blank (str "e7")), none⟩,
   ⟨(.blank (str "e3")), (.iri (str "http:/example.com/p")), (.blank (str "e8")), none⟩,
   ⟨(.blank (str "e3")), (.iri (str "http:/example.com/p")), (.blank (str "e9")), none⟩,
   ⟨(.blank (str "e4")), (.iri (str "http:/example.com/p")), (.blank (str "e0")), none⟩,
   ⟨(.blank (str "e4")), (.iri (str "http:/example.com/p")), (.blank (str "e1")), none⟩,
   ⟨(.blank (str "e4")), (.iri (str "http:/example.com/p")), (.blank (str "e2")), none⟩,
   ⟨(.blank (str "e4")), (.iri (str "http:/example.com/p")), (.blank (str "e3")), none⟩,
   ⟨(.blank (str "e4")), (.iri (str "http:/example.com/p")), (.blank (str "e4")), none⟩,
   ⟨(.blank (str "e4")), (.iri (str "http:/example.com/p")), (.blank (str "e5")), none⟩,
   ⟨(.blank (str "e4")), (.iri (str "http:/example.com/p")), (.blank (str "e6")), none⟩,
   ⟨(.blank (str "e4")), (.iri (str "http:/example.com/p")), (.blank (str "e7")), none⟩,
   ⟨(.blank (str "e4")), (.iri (str "http:/example.com/p")), (.blank (str "e8")), none⟩,
   ⟨(.blank (str "e4")), (.iri (str "http:/example.com/p")), (.blank (str "e9")), none⟩,
   ⟨(.blank (str "e5")), (.iri (str "http:/example.com/p")), (.blank (str "e0")), none⟩,
   ⟨(.blank (str "e5")), (.iri (str "http:/example.com/p")), (.blank (str "e1")), none⟩,
   ⟨(.blank (str "e5")), (.iri (str "http:/example.com/p")), (.blank (str "e2")), none⟩,
   ⟨(.blank (str "e5")), (.iri (str "http:/example.com/p")), (.blank (str "e3")), none⟩,
   ⟨(.blank (str "e5")), (.iri (str "http:/example.com/p")), (.blank (str "e4")), none⟩,
   ⟨(.blank (str "e5")), (.iri (str "http:/example.com/p")), (.blank (str "e5")), none⟩,
   ⟨(.blank (str "e5")), (.iri (str "http:/example.com/p")), (.blank (str "e6")), none⟩,
   ⟨(.blank (str "e5")), (.iri (str "http:/example.com/p")), (.blank (str "e7")), none⟩,
   ⟨(.blank (str "e5")), (.iri (str "http:/example.com/p")), (.blank (str "e8")), none⟩,
   ⟨(.blank (str "e5")), (.iri (str "http:/example.com/p")), (.blank (str "e9")), none⟩,
   ⟨(.blank (str "e6")), (.iri (str "http:/example.com/p")), (.blank (str "e0")), none⟩,
   ⟨(.blank (str "e6")), (.iri (str "http:/example.com/p")), (.blank (str "e1")), none⟩,
   ⟨(.blank (str "e6")), (.iri (str "http:/example.com/p")), (.blank (str "e2")), none⟩,
   ⟨(.blank (str "e6")), (.iri (str "http:/example.com/p")), (.blank (str "e3")), none⟩,
   ⟨(.blank (str "e6")), (.iri (str "http:/example.com/p")), (.blank (str "e4")), none⟩,
   ⟨(.blank (str "e6")), (.iri (str "http:/example.com/p")), (.blank (str "e5")), none⟩,
   ⟨(.blank (str "e6")), (.iri (str "http:/example.com/p")), (.blank (str "e6")), none⟩,
   ⟨(.blank (str "e6")), (.iri (str "http:/example.com/p")), (.blank (str "e7")), none⟩,
   ⟨(.blank (str "e6")), (.iri (str "http:/example.com/p")), (.blank (str "e8")), none⟩,
   ⟨(.blank (str "e6")), (.iri (str "http:/example.com/p")), (.blank (str "e9")), none⟩,
   ⟨(.blank (str "e7")), (.iri (str "http:/example.com/p")), (.blank (str "e0")), none⟩,
   ⟨(.blank (str "e7")), (.iri (str "http:/example.com/p")), (.blank (str "e1")), none⟩,
   ⟨(.blank (str "e7")), (.iri (str "http:/example.com/p")), (.blank (str "e2")), none⟩,
   ⟨(.blank (str "e7")), (.iri (str "http:/example.com/p")), (.blank (str "e3")), none⟩,
   ⟨(.blank (str "e7")), (.iri (str "http:/example.com/p")), (.blank (str "e4")), none⟩,
   ⟨(.blank (str "e7")), (.iri (str "http:/example.com/p")), (.blank (str "e5")), none⟩,
   ⟨(.blank (str "e7")), (.iri (str "http:/example.com/p")), (.blank (str "e6")), none⟩,
   ⟨(.blank (str "e7")), (.iri (str "http:/example.com/p")), (.blank (str "e7")), none⟩,
   ⟨(.blank (str "e7")), (.iri (str "http:/example.com/p")), (.blank (str "e8")), none⟩,
   ⟨(.blank (str "e7")), (.iri (str "http:/example.com/p")), (.blank (str "e9")), none⟩,
   ⟨(.blank (str "e8")), (.iri (str "http:/example.com/p")), (.blank (str "e0")), none⟩,
   ⟨(.blank (str "e8")), (.iri (str "http:/example.com/p")), (.blank (str "e1")), none⟩,
   ⟨(.blank (str "e8")), (.iri (str "http:/example.com/p")), (.blank (str "e2")), none⟩,
   ⟨(.blank (str "e8")), (.iri (str "http:/example.com/p")), (.blank (str "e3")), none⟩,
   ⟨(.blank (str "e8")), (.iri (str "http:/example.com/p")), (.blank (str "e4")), none⟩,
   ⟨(.blank (str "e8")), (.iri (str "http:/example.com/p")), (.blank (str "e5")), none⟩,
   ⟨(.blank (str "e8")), (.iri (str "http:/example.com/p")), (.blank (str "e6")), none⟩,
   ⟨(.blank (str "e8")), (.iri (str "http:/example.com/p")), (.blank (str "e7")), none⟩,
   ⟨(.blank (str "e8")), (.iri (str "http:/example.com/p")), (.blank (str "e8")), none⟩,
   ⟨(.blank (str "e8")), (.iri (str "http:/example.com/p")), (.blank (str "e9")), none⟩,
   ⟨(.blank (str "e9")), (.iri (str "http:/example.com/p")), (.blank (str "e0")), none⟩,
   ⟨(.blank (str "e9")), (.iri (str "http:/example.com/p")), (.blank (str "e1")), none⟩,
   ⟨(.blank (str "e9")), (.iri (str "http:/example.com/p")), (.blank (str "e2")), none⟩,
   ⟨(.blank (str "e9")), (.iri (str "http:/example.com/p")), (.blank (str "e3")), none⟩,
   ⟨(.blank (str "e9")), (.iri (str "http:/example.com/p")), (.blank (str "e4")), none⟩,
   ⟨(.blank (str "e9")), (.iri (str "http:/example.com/p")), (.blank (str "e5")), none⟩,
   ⟨(.blank (str "e9")), (.iri (str "http:/example.com/p")), (.blank (str "e6")), none⟩,
   ⟨(.blank (str "e9")), (.iri (str "http:/example.com/p")), (.blank (str "e7")), none⟩,
   ⟨(.blank (str "e9")), (.iri (str "http:/example.com/p")), (.blank (str "e8")), none⟩,
   ⟨(.blank (str "e9")), (.iri (str "http:/example.com/p")), (.blank (str "e9")), none⟩]


/-- Tests 002 (ground triple), 003, 005, 017 (one blank node), 021, 022 (circles of two:
    symmetric), 043 (language tag), 062 (datatypes): the stand-in gives exactly the official
    canonical form. -/
theorem testsuite_exact_small :
    (canonicalize testParams test002in).toOption = some test002out ∧
    (canonicalize testParams test003in).toOption = some test003out ∧
    (canonicalize testParams test005in).toOption = some test005out ∧
    (canonicalize testParams test017in).toOption = some test017out ∧
    (canonicalize testParams test021in).toOption = some test021out ∧
    (canonicalize testParams test022in).toOption = some test022out ∧
    (canonicalize testParams test043in).toOption = some test043out ∧
    (canonicalize testParams test062in).toOption = some test062out := by
  decide +kernel

/-- Test 060 ("n-quads escaping"): no blank nodes, so the canonical form is independent of the
    hash; the Appendix A escaping rules (ECHAR, UCHAR with uppercase HEX, native characters,
    xsd:string without datatype, IRIs with native characters) reproduce the official output
    exactly. -/
theorem testsuite_060_escaping :
    (canonicalize testParams test060in).toOption = some test060out := by
  decide +kernel

/-- Tests 020 (diamond), 024 (double circle of 3), 063 (diamond with _:b): equal to the official
    output up to a renaming of the canonical labels (with SHA-256 the labels come in another
    order). -/
theorem testsuite_up_to_labels :
    ((canonicalize testParams test020in).toOption.map fun o => equalUpToLabels o test020outD 3) = some true ∧
    ((canonicalize testParams test024in).toOption.map fun o => equalUpToLabels o test024outD 3) = some true ∧
    ((canonicalize testParams test063in).toOption.map fun o => equalUpToLabels o test063outD 3) = some true := by
  decide +kernel

/-- Test 074 ("poison - Clique Graph (negative test)", expected: an error): with a small guard the
    translation raises the poison error instead of exploring the 9! permutations. -/
theorem testsuite_074_poison :
    (match canonicalize ⟨idHash, cpLt, ⟨1, 20⟩, true⟩ test074in with
     | .error _ => true | .ok _ => false) = true := by
  decide +kernel
