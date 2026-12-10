import Lean.Elab.Term

/-!
# RDF 1.1 N-Triples, N-Quads, Turtle, TriG: shared base

Full Lean translation of the four RDF 1.1 concrete syntaxes (see
`audit/semweb/coverage/turtle-family.md`).  This file holds what the four documents share:

* code points and texts (documents are lists of Unicode code points, `Nat`);
* a small regular-expression engine (`Re`) with an executable matcher, in which every
  terminal production of the four grammars is written exactly as the EBNF states it;
* the terminals that are literally the same in all four documents;
* escape processing (`\uXXXX`, `\UXXXXXXXX`, `\t \b \n \r \f \" \' \\`, reserved-character
  escapes);
* RDF terms, triples and quads as the parsers build them, and a graph-isomorphism check for
  comparing parser output with the documents' expected triples;
* the parameters the documents delegate (IRI resolution, default base IRI, absolute-IRI test).

Modelling notes:
* All matching is by structural recursion on a fuel argument (no well-founded recursion, so
  everything reduces in the kernel).  The fuel handed to `Re.runAll` is
  `length input + 2 * size regex + 4`, which is enough because every iteration of a `star`
  consumes at least one code point.
* Unicode character classes: the grammars give every class as an explicit list of code point
  ranges (`PN_CHARS_BASE` etc.), so nothing beyond ASCII had to be made a parameter.
-/

namespace Owl2Verify.SemWeb.Full.TurtleFamily

/-- A Unicode code point (the documents allow U+0000 to U+10FFFF). -/
abbrev CP := Nat

/-- A document or a piece of one: a list of code points. -/
abbrev Text := List Nat

/-- Code points of a Lean string.  Fine for short strings; the kernel evaluates it in time
quadratic in the length, so documents in `example`s use the macro `cps!` instead. -/
def cps (s : String) : Text := s.toList.map Char.toNat

open Lean in
/-- `cps! "text"` is the list of code points of the string literal, computed when the term is
elaborated (so the kernel sees a plain list of numerals). -/
macro "cps! " s:str : term => do
  let l := s.getString.toList.map fun c => Syntax.mkNumLit (toString c.toNat)
  `(([$(l.toArray),*] : Text))

/-! ## Regular expressions with an executable matcher -/

/-- Regular expressions over code points: exactly the EBNF operators used by the terminal
productions of the four grammars (`[a-z]`, `[^...]`, strings, sequence, `|`, `*`, `+`, `?`). -/
inductive Re where
  /-- `[a-zA-Z#x00C0-#x00D6]`: one code point in one of the closed ranges. -/
  | cls (rs : List (Nat × Nat))
  /-- `[^#x22#x5C]`: one code point of U+0000..U+10FFFF in none of the ranges. -/
  | ncls (rs : List (Nat × Nat))
  /-- a quoted string of the EBNF: the exact code point sequence. -/
  | lit (w : Text)
  /-- the empty word. -/
  | eps
  /-- `a b`. -/
  | seq (a b : Re)
  /-- `a | b`. -/
  | alt (a b : Re)
  /-- `a*`. -/
  | star (a : Re)
  /-- `a+`. -/
  | plus (a : Re)
  /-- `a?`. -/
  | opt (a : Re)

namespace Re

/-- Node count (used only to size the fuel). -/
def size : Re → Nat
  | .cls _ => 1
  | .ncls _ => 1
  | .lit _ => 1
  | .eps => 1
  | .seq a b => a.size + b.size + 1
  | .alt a b => a.size + b.size + 1
  | .star a => a.size + 1
  | .plus a => a.size + 1
  | .opt a => a.size + 1

/-- `c` lies in one of the closed ranges. -/
def inRanges (rs : List (Nat × Nat)) (c : Nat) : Bool :=
  rs.any fun r => decide (r.1 ≤ c) && decide (c ≤ r.2)

/-- Remove the word `w` from the front of `s`. -/
def dropPrefix : Text → Text → Option Text
  | [], s => some s
  | _ :: _, [] => none
  | a :: w, b :: s => if a = b then dropPrefix w s else none

/-- The empty word is in the language. -/
def nullable : Re → Bool
  | .cls _ => false
  | .ncls _ => false
  | .lit w => w.isEmpty
  | .eps => true
  | .seq a b => nullable a && nullable b
  | .alt a b => nullable a || nullable b
  | .star _ => true
  | .plus a => nullable a
  | .opt _ => true

/-- Matcher in accumulator/continuation style (linear time): `run n r x k acc` matches `r` at
the front of `x` and, for every possible remainder `y`, continues with `k y`, which prepends its
results to its accumulator argument.  A `star` whose body can match the empty word only iterates
on remainders that differ from the current one.  Structural recursion on the fuel `n`. -/
def run : Nat → Re → Text → (Text → List Text → List Text) → List Text → List Text
  | 0, _, _, _, acc => acc
  | _ + 1, .cls rs, s, k, acc =>
      match s with
      | [] => acc
      | c :: t => if inRanges rs c then k t acc else acc
  | _ + 1, .ncls rs, s, k, acc =>
      match s with
      | [] => acc
      | c :: t => if decide (c ≤ 0x10FFFF) && !inRanges rs c then k t acc else acc
  | _ + 1, .lit w, s, k, acc =>
      match dropPrefix w s with
      | none => acc
      | some t => k t acc
  | _ + 1, .eps, x, k, acc => k x acc
  | n + 1, .seq a b, x, k, acc => run n a x (fun y acc' => run n b y k acc') acc
  | n + 1, .alt a b, x, k, acc => run n a x k (run n b x k acc)
  | n + 1, .star a, x, k, acc =>
      k x (run n a x
        (fun y acc' => if nullable a && decide (y = x) then acc' else run n (.star a) y k acc')
        acc)
  | n + 1, .plus a, x, k, acc => run n (.seq a (.star a)) x k acc
  | n + 1, .opt a, x, k, acc => k x (run n a x k acc)

/-- Result collector: keep every remainder. -/
def collect : Text → List Text → List Text := fun y acc => y :: acc

/-- All remainders of matching `r` against a prefix of `s`. -/
def runAll (r : Re) (s : Text) : List Text :=
  run (s.length + 2 * r.size + 4) r s collect []

/-- The whole of `s` is in the language of `r`. -/
def accepts (r : Re) (s : Text) : Bool := (r.runAll s).any List.isEmpty

/-- The remainder after the longest non-empty prefix of `s` matched by `r`
("the longest match is chosen"). -/
def longest (r : Re) (s : Text) : Option Text :=
  let n := s.length
  (r.runAll s).foldl
    (fun best t =>
      if decide (t.length < n) then
        match best with
        | none => some t
        | some b => if decide (t.length < b.length) then some t else best
      else best)
    none

/-- The code points of a Lean string as a literal. -/
def str (s : String) : Re := .lit (cps s)
/-- A single code point. -/
def chr (c : Nat) : Re := .lit [c]
/-- Case-insensitive keyword (`"BASE"`, `"PREFIX"`, `"GRAPH"` in double quotes in the grammar). -/
def ci (s : String) : Re :=
  (cps s).foldr
    (fun c acc =>
      .seq (.cls (if c ≥ 65 ∧ c ≤ 90 then [(c, c), (c + 32, c + 32)]
                   else if c ≥ 97 ∧ c ≤ 122 then [(c, c), (c - 32, c - 32)] else [(c, c)])) acc)
    .eps

end Re

def pickLongest {α : Type} (cands : List (Re × (Text → α))) (s : Text) : Option (α × Text) :=
  let n := s.length
  (cands.foldl
    (fun (best : Option (α × Text)) c =>
      match c.1.longest s with
      | none => best
      | some rem =>
          match best with
          | none => some (c.2 (s.take (n - rem.length)), rem)
          | some (_, brem) =>
              if decide (rem.length < brem.length) then some (c.2 (s.take (n - rem.length)), rem)
              else best)
    none)

/-! ## Terminals shared by all four grammars -/

/-- Character ranges used below. -/
def rUpper : Nat × Nat := (0x41, 0x5A)
def rLower : Nat × Nat := (0x61, 0x7A)
def rDigit : Nat × Nat := (0x30, 0x39)

/-- `HEX ::= [0-9] | [A-F] | [a-f]`
(N-Triples [162s], N-Quads [162s], Turtle [171s], TriG [171]). -/
def HEX : Re := .cls [(0x30, 0x39), (0x41, 0x46), (0x61, 0x66)]

/-- `UCHAR ::= '\u' HEX HEX HEX HEX | '\U' HEX HEX HEX HEX HEX HEX HEX HEX`
(N-Triples [10], N-Quads [12], Turtle [26], TriG [27]). -/
def UCHAR : Re :=
  .alt (.seq (.str "\\u") (.seq HEX (.seq HEX (.seq HEX HEX))))
       (.seq (.str "\\U") (.seq HEX (.seq HEX (.seq HEX (.seq HEX
         (.seq HEX (.seq HEX (.seq HEX HEX))))))))

/-- `ECHAR ::= '\' [tbnrf"'\]` (N-Triples [153s], N-Quads [153s], Turtle [159s], TriG [159s]). -/
def ECHAR : Re :=
  .seq (.chr 0x5C) (.cls [(0x74, 0x74), (0x62, 0x62), (0x6E, 0x6E), (0x72, 0x72), (0x66, 0x66),
    (0x22, 0x22), (0x27, 0x27), (0x5C, 0x5C)])

/-- `IRIREF ::= '<' ([^#x00-#x20<>"{}|^`\] | UCHAR)* '>'`
(N-Triples [8], N-Quads [10], Turtle [18], TriG [19]). -/
def IRIREF : Re :=
  .seq (.chr 0x3C)
    (.seq (.star (.alt (.ncls [(0, 0x20), (0x3C, 0x3C), (0x3E, 0x3E), (0x22, 0x22), (0x7B, 0x7B),
        (0x7D, 0x7D), (0x7C, 0x7C), (0x5E, 0x5E), (0x60, 0x60), (0x5C, 0x5C)]) UCHAR))
      (.chr 0x3E))

/-- `STRING_LITERAL_QUOTE ::= '"' ([^#x22#x5C#xA#xD] | ECHAR | UCHAR)* '"'`
(N-Triples [9], N-Quads [11], Turtle [22], TriG [23]). -/
def STRING_LITERAL_QUOTE : Re :=
  .seq (.chr 0x22)
    (.seq (.star (.alt (.ncls [(0x22, 0x22), (0x5C, 0x5C), (0xA, 0xA), (0xD, 0xD)])
        (.alt ECHAR UCHAR)))
      (.chr 0x22))

/-- `LANGTAG ::= '@' [a-zA-Z]+ ('-' [a-zA-Z0-9]+)*`
(N-Triples/N-Quads/Turtle/TriG [144s]). -/
def LANGTAG : Re :=
  .seq (.chr 0x40)
    (.seq (.plus (.cls [rUpper, rLower]))
      (.star (.seq (.chr 0x2D) (.plus (.cls [rUpper, rLower, rDigit])))))

/-- `PN_CHARS_BASE` with the explicit code point ranges of the grammars
(N-Triples [157s], N-Quads [157s], Turtle [163s], TriG [163s]). -/
def PN_CHARS_BASE : Re :=
  .cls [rUpper, rLower, (0xC0, 0xD6), (0xD8, 0xF6), (0xF8, 0x2FF), (0x370, 0x37D),
    (0x37F, 0x1FFF), (0x200C, 0x200D), (0x2070, 0x218F), (0x2C00, 0x2FEF), (0x3001, 0xD7FF),
    (0xF900, 0xFDCF), (0xFDF0, 0xFFFD), (0x10000, 0xEFFFF)]

/-- The extra characters of `PN_CHARS` beyond `PN_CHARS_U`:
`'-' | [0-9] | #x00B7 | [#x0300-#x036F] | [#x203F-#x2040]`. -/
def PN_CHARS_EXTRA : Re := .cls [(0x2D, 0x2D), rDigit, (0xB7, 0xB7), (0x300, 0x36F), (0x203F, 0x2040)]

/-- `WS ::= #x20 | #x9 | #xD | #xA` (Turtle [161s], TriG [161s]). -/
def WS : Re := .cls [(0x20, 0x20), (0x9, 0x9), (0xD, 0xD), (0xA, 0xA)]

/-! ## Escape processing (Turtle §6.4, TriG §4.4, N-Triples §7, N-Quads §4) -/

/-- Value of a hexadecimal digit. -/
def hexVal (c : Nat) : Option Nat :=
  if 0x30 ≤ c ∧ c ≤ 0x39 then some (c - 0x30)
  else if 0x41 ≤ c ∧ c ≤ 0x46 then some (c - 0x41 + 10)
  else if 0x61 ≤ c ∧ c ≤ 0x66 then some (c - 0x61 + 10)
  else none

/-- Value of a string of hexadecimal digits, most significant first. -/
def hexNum : Text → Option Nat
  | cs => cs.foldl (fun acc c => match acc, hexVal c with
      | some a, some d => some (a * 16 + d)
      | _, _ => none) (some 0)

/-- String escape sequences `\t \b \n \r \f \" \' \\` and their code points
(Turtle §6.4 table "string escape sequences"). -/
def echarValue : Nat → Option Nat
  | 0x74 => some 0x09   -- \t
  | 0x62 => some 0x08   -- \b
  | 0x6E => some 0x0A   -- \n
  | 0x72 => some 0x0D   -- \r
  | 0x66 => some 0x0C   -- \f
  | 0x22 => some 0x22   -- \"
  | 0x27 => some 0x27   -- \'
  | 0x5C => some 0x5C   -- \\
  | _ => none

/-- Reserved character escape sequences: `'\'` followed by one of `~.-!$&'()*+,;=/?#@%_`
(Turtle §6.4; the production `PN_LOCAL_ESC` lists the same characters). -/
def reservedChars : Text := cps! "~.-!$&'()*+,;=/?#@%_"

/-- Turtle §6.4: the three kinds of escape sequences, each usable in certain contexts only
("Context where each kind of escape sequence can be used").  `numeric`: `\u`, `\U`;
`strEsc`: `\t \b \n \r \f \" \' \\`; `reserved`: `\~ \. ...`.  The function is total; on text
that matches the corresponding terminal production it decodes exactly as the spec says. -/
def unescape (numeric strEsc reserved : Bool) : Text → Text
  | [] => []
  | 0x5C :: 0x75 :: a :: b :: c :: d :: rest =>
      match numeric, hexNum [a, b, c, d] with
      | true, some v => v :: unescape numeric strEsc reserved rest
      | _, _ => 0x5C :: 0x75 :: unescape numeric strEsc reserved (a :: b :: c :: d :: rest)
  | 0x5C :: 0x55 :: a :: b :: c :: d :: e :: f :: g :: h :: rest =>
      match numeric, hexNum [a, b, c, d, e, f, g, h] with
      | true, some v => v :: unescape numeric strEsc reserved rest
      | _, _ => 0x5C :: 0x55 :: unescape numeric strEsc reserved (a :: b :: c :: d :: e :: f :: g :: h :: rest)
  | 0x5C :: c :: rest =>
      match strEsc, echarValue c with
      | true, some v => v :: unescape numeric strEsc reserved rest
      | _, _ =>
          if reserved && reservedChars.contains c then c :: unescape numeric strEsc reserved rest
          else 0x5C :: c :: unescape numeric strEsc reserved rest
  | c :: rest => c :: unescape numeric strEsc reserved rest

/-- Escapes allowed in IRIs (`IRIREF`, also in `@prefix`/`@base`): numeric only. -/
def unescapeIri : Text → Text := unescape true false false
/-- Escapes allowed in strings: numeric and string escapes. -/
def unescapeString : Text → Text := unescape true true false
/-- Escapes allowed in local names (`PN_LOCAL`): reserved-character escapes only. -/
def unescapeLocal : Text → Text := unescape false false true


/-- Text without a backslash is unchanged by escape processing, in every context. -/
theorem unescape_no_backslash (a b c : Bool) :
    ∀ t : Text, 0x5C ∉ t → unescape a b c t = t := by
  intro t
  induction t with
  | nil => intro _; simp [unescape]
  | cons x xs ih =>
    intro h
    have hx : x ≠ 0x5C := fun e => h (e ▸ List.mem_cons_self)
    have hxs : 0x5C ∉ xs := fun e => h (List.mem_cons_of_mem _ e)
    rw [unescape.eq_def]
    split
    all_goals first
      | (simp_all)
      | skip

/-! ## RDF terms, triples, quads -/

/-- RDF terms as the parsers construct them (RDF 1.1 Concepts): IRIs, blank nodes and
literals.  Blank nodes are abstract; here they are numbered by the parser's allocator.
A literal carries its lexical form, datatype IRI and optional language tag
(datatype `rdf:langString` exactly when a tag is present). -/
inductive Term where
  | iri (i : Text)
  | bnode (n : Nat)
  | lit (lex : Text) (dt : Text) (lang : Option Text)
  deriving DecidableEq, Repr

/-- An RDF triple. -/
structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr

/-- A triple together with the graph it belongs to (`none` = default graph). -/
structure Quad where
  g : Option Term
  t : Triple
  deriving DecidableEq, Repr

/-- RDF 1.1 Concepts §3.1: subject IRI or blank node, predicate IRI (as a Boolean test). -/
def Triple.wf (t : Triple) : Bool :=
  (match t.s with | .lit .. => false | _ => true) && (match t.p with | .iri _ => true | _ => false)

/-- Well-formed triple (RDF 1.1 Concepts §3.1). -/
def Triple.WF (t : Triple) : Prop := t.wf = true

/-- RDF 1.1 Concepts: a graph name is an IRI or a blank node. -/
def Quad.wf (q : Quad) : Bool :=
  q.t.wf && (match q.g with | some (.lit ..) => false | _ => true)

def Quad.WF (q : Quad) : Prop := q.wf = true

def rdfNS : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def xsdNS : String := "http://www.w3.org/2001/XMLSchema#"
def rdfType : Text := cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
def rdfFirst : Text := cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#first"
def rdfRest : Text := cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest"
def rdfNil : Text := cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#nil"
def rdfLangString : Text := cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"
def xsdString : Text := cps! "http://www.w3.org/2001/XMLSchema#string"
def xsdInteger : Text := cps! "http://www.w3.org/2001/XMLSchema#integer"
def xsdDecimal : Text := cps! "http://www.w3.org/2001/XMLSchema#decimal"
def xsdDouble : Text := cps! "http://www.w3.org/2001/XMLSchema#double"
def xsdBoolean : Text := cps! "http://www.w3.org/2001/XMLSchema#boolean"

/-! ## Parameters delegated by the documents -/

/-- What the four documents delegate elsewhere.
* `resolve base ref` : relative IRI resolution "as per RFC3986 using only the basic algorithm in
  section 5.2" (Turtle §6.3, TriG §4.3).  Parameter: no RFC 3986 implementation is assumed
  beyond this type.
* `initialBase` : the base IRI when no `@base` has been seen (RFC 3986 §5.1.1-5.1.4: embedded,
  encapsulating entity, retrieval URI or default base).
* `isAbsolute` : "IRIs may be written only as absolute IRIs" (N-Triples §2.2, N-Quads §2.2). -/
structure Params where
  resolve : Text → Text → Text
  initialBase : Text
  isAbsolute : Text → Bool

/-- Errors a parser can report.  The documents "do not define how parsers handle
non-conforming input" (Turtle §5, TriG §3); this type only records which check failed. -/
inductive Err where
  | lexical (rest : Text)        -- no terminal matches here
  | syntax                       -- token sequence not derivable from the grammar
  | undefinedPrefix (p : Text)   -- "The namespaces map MUST have a corresponding namespace"
  | relativeIri (i : Text)       -- N-Triples/N-Quads: IRI not absolute
  | internal                     -- an invariant of the semantic function was violated
  deriving Repr


/-! ## RDF datasets (RDF 1.1 Concepts §4) -/

/-- An RDF dataset: one default graph and zero or more named graphs (graph name: IRI or blank
node).  Graphs are triple lists read as sets. -/
structure Dataset where
  defaultGraph : List Triple
  named : List (Term × List Triple)
  deriving Repr

/-- The dataset of a quad list; `extraLabels` are names of graphs that may be empty (TriG can
write them, N-Quads cannot). -/
def Dataset.ofQuads (qs : List Quad) (extraLabels : List Term := []) : Dataset :=
  let labels := ((qs.filterMap Quad.g) ++ extraLabels).eraseDups
  ⟨(qs.filter fun q => q.g.isNone).map Quad.t |>.eraseDups,
   labels.map fun g => (g, (qs.filter fun q => decide (q.g = some g)).map Quad.t |>.eraseDups)⟩

/-! ## Graph isomorphism (for comparing with the documents' expected triples) -/

/-- All permutations of a list. -/
def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ x :: p.drop i

def Term.bnodes : Term → List Nat
  | .bnode n => [n]
  | _ => []

def Triple.bnodes (t : Triple) : List Nat := t.s.bnodes ++ t.p.bnodes ++ t.o.bnodes
def Quad.bnodes (q : Quad) : List Nat :=
  (match q.g with | some g => g.bnodes | none => []) ++ q.t.bnodes

/-- Rename blank nodes by an association list. -/
def Term.rename (f : List (Nat × Nat)) : Term → Term
  | .bnode n => .bnode ((f.lookup n).getD n)
  | t => t

def Triple.rename (f : List (Nat × Nat)) (t : Triple) : Triple :=
  ⟨t.s.rename f, t.p.rename f, t.o.rename f⟩

def Quad.rename (f : List (Nat × Nat)) (q : Quad) : Quad :=
  ⟨q.g.map (Term.rename f), q.t.rename f⟩

/-- Equal as sets. -/
def sameSet {α : Type} [DecidableEq α] (a b : List α) : Bool :=
  a.all (fun x => b.contains x) && b.all (fun x => a.contains x)

/-- Graph isomorphism (RDF 1.1 Concepts §3.6): a bijection of blank nodes mapping one triple
set onto the other.  Brute force over all bijections; for the small documents of the specs. -/
def isoTriples (g1 g2 : List Triple) : Bool :=
  let b1 := (g1.flatMap Triple.bnodes).eraseDups
  let b2 := (g2.flatMap Triple.bnodes).eraseDups
  decide (b1.length = b2.length) &&
    (perms b2).any fun p => sameSet (g1.map (Triple.rename (b1.zip p))) g2

/-- Dataset isomorphism for quad lists (same bijection on blank nodes everywhere). -/
def isoQuads (g1 g2 : List Quad) : Bool :=
  let b1 := (g1.flatMap Quad.bnodes).eraseDups
  let b2 := (g2.flatMap Quad.bnodes).eraseDups
  decide (b1.length = b2.length) &&
    (perms b2).any fun p => sameSet (g1.map (Quad.rename (b1.zip p))) g2


/-! ## A concrete parameter set, for the documents' examples only -/

/-- Characters allowed in a URI scheme after the first letter (RFC 3986 §3.1). -/
def schemeRest : Text → Bool
  | [] => false
  | c :: r =>
      if c = 0x3A then true
      else if (0x41 ≤ c ∧ c ≤ 0x5A) ∨ (0x61 ≤ c ∧ c ≤ 0x7A) ∨ (0x30 ≤ c ∧ c ≤ 0x39) ∨
          c = 0x2B ∨ c = 0x2D ∨ c = 0x2E then schemeRest r
      else false

/-- The text starts with `scheme ':'`. -/
def hasScheme : Text → Bool
  | [] => false
  | c :: r => if (0x41 ≤ c ∧ c ≤ 0x5A) ∨ (0x61 ≤ c ∧ c ≤ 0x7A) then schemeRest r else false

/-- A deliberately naive stand-in for RFC 3986 §5.2: absolute references are kept, `#frag`
replaces the fragment, anything else is appended to the base up to its last `/`.  Used only to
run the documents' examples; it is NOT the resolution algorithm the documents call for. -/
def simpleResolve (base ref : Text) : Text :=
  if hasScheme ref then ref
  else match ref with
    | [] => base
    | 0x23 :: _ => base.takeWhile (fun c => c ≠ 0x23) ++ ref
    | _ => (base.reverse.dropWhile (fun c => c ≠ 0x2F)).reverse ++ ref

/-- Test parameters: naive resolution, no initial base, scheme test for absoluteness. -/
def testParams : Params := ⟨simpleResolve, [], hasScheme⟩

/-- Same, with a given initial base IRI. -/
def testParamsBase (b : String) : Params := ⟨simpleResolve, cps b, hasScheme⟩

open Lean in
/-- Test term: IRI. -/
macro "iri! " s:str : term => `(Term.iri (cps! $s))
open Lean in
/-- Test triple of three IRIs. -/
macro "spo! " s:str p:str o:str : term => `((⟨Term.iri (cps! $s), Term.iri (cps! $p), Term.iri (cps! $o)⟩ : Triple))
open Lean in
/-- Test term: plain (`xsd:string`) literal. -/
macro "str! " s:str : term => `(Term.lit (cps! $s) xsdString none)
open Lean in
/-- Test term: language-tagged literal. -/
macro "lang! " s:str t:str : term => `(Term.lit (cps! $s) rdfLangString (some (cps! $t)))
open Lean in
/-- Test term: typed literal. -/
macro "typed! " s:str d:str : term => `(Term.lit (cps! $s) (cps! $d) none)

end Owl2Verify.SemWeb.Full.TurtleFamily
