import Owl2Verify.SemWeb.Full.RifDtb.Lexical

/-!
  Owl2Verify.SemWeb.Full.RifDtb.Syntax
  RIF-DTB Sections 2.2 (Base and Prefix directives), 2.2.2 (shortcuts for constants: the EBNF),
  2.2.3 (relative IRIs), 3.1 (syntax of built-ins) and Section 6 (Appendix: schemas for
  externally defined terms, coherent sets of external schemas).
-/
namespace Owl2Verify.SemWeb.Full.RifDtb

/-! ### 2.2 The Base and Prefix directives -/

/-- Sec. 2.2: "a prefix p ... is an alphanumeric string ... a sequence of ASCII characters,
    where each character is a letter, a digit, or an underscore "_", and the first character is
    a letter". -/
def isPrefixName (p : String) : Bool :=
  match p.toList with
  | [] => false
  | c :: r => isAlphaC c && r.all (fun x => isAlphaC x || isDigitC x || x == '_')

/-- The directives of a document: at most one `Base(<iri>)` (Sec. 2.2.3 "At most one base
    directive per document is allowed") and `Prefix(p <v>)` directives. -/
structure Directives where
  base : Option String
  prefixes : List (String × String)

/-- Sec. 2.2: "Base(<iri>), where iri is a Unicode string in the form of an absolute IRI";
    "Prefix(p <v>) ... p is an alphanumeric string and the expansion v is a string that forms an
    IRI"; the expansions are taken to be absolute IRIs here. -/
def Directives.wf (P : Params) (d : Directives) : Bool :=
  (match d.base with | none => true | some b => isAbsIri b) &&
  d.prefixes.all (fun pv => isPrefixName pv.1 && isAbsIri pv.2) &&
  (d.prefixes.map (·.1)).eraseDups.length == d.prefixes.length

/-- The five prefixes this document assumes in all RIF documents (Sec. 2.2). -/
def standardPrefixes : List (String × String) :=
  [("xs", Dt.xsNs), ("rdf", Dt.rdfNs), ("rif", Dt.rifNs), ("func", Dt.funcNs),
   ("pred", Dt.predNs)]

/-! ### 2.2.3 Relative IRIs -/

/-- PARAMETER: the basic reference-resolution algorithm of RFC 3986 Sec. 5.2, without any
    normalisation (Sec. 2.2.3).  `resolve base ref`. -/
abbrev IriResolver := String → String → String

/-- `remove_dot_segments` (RFC 3986 Sec. 5.2.4) on a path given as a list of segments. -/
def removeDots : List CS → List CS → List CS
  | [], out => out.reverse
  | seg :: rest, out =>
    if seg == ['.'] then
      (if rest.isEmpty then ([] :: out).reverse else removeDots rest out)
    else if seg == ['.', '.'] then
      (if rest.isEmpty then ([] :: out.drop 1).reverse else removeDots rest (out.drop 1))
    else removeDots rest (seg :: out)

/-- Best-effort concrete resolver: scheme-bearing references are unchanged, otherwise the
    reference is merged with the path of the base (RFC 3986 5.2.2/5.2.3) and dot segments are
    removed.  Query and fragment handling is simplified (they are treated as part of the last
    path segment); it is a reference implementation for examples, not a parameter claim. -/
def resolveBasic (base rel : String) : String :=
  let b := base.toList
  let r := rel.toList
  let hasScheme (l : CS) : Bool :=
    match l.span (fun x => isAlphaC x || isDigitC x || x == '+' || x == '-' || x == '.') with
    | (sch, ':' :: _) => !sch.isEmpty && isAlphaC sch.head!
    | _ => false
  if hasScheme r then rel
  else
    -- split base into scheme://authority and path
    let (sch, afterSch) := b.span (· != ':')
    let afterSch := afterSch.drop 1
    let (auth, path) : CS × CS :=
      match afterSch with
      | '/' :: '/' :: rest => let (a, p) := rest.span (· != '/'); ('/' :: '/' :: a, p)
      | _ => ([], afterSch)
    let prefixStr : CS := sch ++ ':' :: auth
    match r with
    | [] => base
    | '/' :: '/' :: _ => mkStr (sch ++ ':' :: r)
    | '/' :: _ => mkStr (prefixStr ++ '/' :: ((removeDots ((r.drop 1).splitOn '/') []).intersperse ['/']).flatten)
    | _ =>
      let basePath : CS := if path.isEmpty && !auth.isEmpty then ['/'] else path
      let dir := (basePath.reverse.dropWhile (· != '/')).reverse
      let merged := dir ++ r
      let segs := (merged.drop 1).splitOn '/'
      mkStr (prefixStr ++ '/' :: ((removeDots segs []).intersperse ['/']).flatten)

/-- Resolve an IRI reference of a document with respect to its base directive: absolute IRIs are
    unchanged, relative ones are combined with the base (Sec. 2.2.3). -/
def Directives.resolveIri (P : Params) (res : IriResolver) (d : Directives) (i : String) : String :=
  if isAbsIri i then i else match d.base with | some b => res b i | none => i

/-! ### 2.2.2 Shortcuts for constants in the presentation syntax -/

/-- `SYMSPACE ::= ANGLEBRACKIRI | CURIE` -/
inductive SymRef where
  | angle (iri : String)
  | curie (pfx localPart : String)
  deriving DecidableEq, Repr

/-- `Const ::= '"' UNICODESTRING '"^^' SYMSPACE | CONSTSHORT`, with the `CONSTSHORT` alternatives:
    angle-bracket IRI / CURIE (= `rif:iri`), quoted string (= `xs:string`), `NumericLiteral`
    (= `xs:integer`, `xs:decimal` or `xs:double`), `'_' NCName` (= `rif:local`) and
    `"..."@langtag` (= `rdf:PlainLiteral`). -/
inductive ConstSyntax where
  | long (lit : String) (space : SymRef)
  | shortIri (r : SymRef)
  | shortString (s : String)
  | shortNumeric (text : String)
  | shortLocal (ncname : String)
  | shortPlain (s langtag : String)
  deriving DecidableEq, Repr

/-- The three `NumericLiteral` alternatives distinguished by Sec. 2.2.2: integers (digits only),
    decimals (a `.` but no exponent), doubles (an exponent); optional sign. -/
def classifyNumeric (t : String) : Option Dt :=
  let (_, r) := parseSign t.toList
  let (ip, rest) := r.span isDigitC
  let expOk : CS → Bool
    | e :: r' =>
      (e == 'e' || e == 'E') && allDigits (match r' with | '+' :: x => x | '-' :: x => x | x => x)
    | [] => false
  match rest with
  | [] => if ip.isEmpty then none else some .integer
  | '.' :: r2 =>
    let (fp, r3) := r2.span isDigitC
    if ip.isEmpty && fp.isEmpty then none
    else if r3.isEmpty then some .decimal
    else if expOk r3 then some .double else none
  | r2 => if !ip.isEmpty && expOk r2 then some .double else none

/-- Expansion of the abbreviations of Sec. 2.2.2 into the long form `"literal"^^<symbolSpaceIri>`.
    A CURIE `p:l` expands to the expansion of `p` followed by `l`; relative IRIs are resolved
    against the base. `none`: unknown prefix, non-numeric text, or `_x` with `x` no NCName. -/
def Directives.expandRef (P : Params) (res : IriResolver) (d : Directives) : SymRef → Option String
  | .angle i => some (d.resolveIri P res i)
  | .curie p l => (d.prefixes.lookup p).map (· ++ l)

def Directives.expand (P : Params) (res : IriResolver) (d : Directives) :
    ConstSyntax → Option Const
  | .long lit sp => (d.expandRef P res sp).map (fun i => ⟨lit, i⟩)
  | .shortIri r => (d.expandRef P res r).map (fun i => ⟨i, Dt.rifNs ++ "iri"⟩)
  | .shortString s => some ⟨s, Dt.string.iri⟩
  | .shortNumeric t => (classifyNumeric t).map (fun dt => ⟨t, dt.iri⟩)
  | .shortLocal n => if isNCName n.toList then some ⟨n, Dt.rifNs ++ "local"⟩ else none
  | .shortPlain s l => some ⟨s ++ "@" ++ l, Dt.plainLiteral.iri⟩

/-! ### 3.1 Syntax of built-ins; Section 6 Schemas for externally defined terms -/

/-- Terms of the presentation syntax needed for external schemas (RIF-FLD/BLD): variables,
    constants, positional terms `f(t1 ... tn)`, named-argument terms `f(n1->t1 ...)`
    (arguments are `slot`s), frames `o[k1->v1 ...]`, equality, membership and subclass formulas,
    lists `List(t1 ... tn | tail)` (the tail list has length 0 or 1) and `External(t)`. -/
inductive Term where
  | var (name : String)
  | const (c : Const)
  | nm (name : String)
  | pos (f : Term) (args : List Term)
  | named (f : Term) (args : List Term)
  | slot (k v : Term)
  | frame (o : Term) (slots : List Term)
  | eq (l r : Term)
  | member (o c : Term)
  | subclass (a b : Term)
  | list (items : List Term) (tail : List Term)
  | external (t : Term)

mutual
def Term.beq : Term → Term → Bool
  | .var a, .var b => a == b
  | .const a, .const b => a == b
  | .nm a, .nm b => a == b
  | .pos f as, .pos g bs => Term.beq f g && Term.beqL as bs
  | .named f as, .named g bs => Term.beq f g && Term.beqL as bs
  | .slot k v, .slot k' v' => Term.beq k k' && Term.beq v v'
  | .frame o as, .frame o' bs => Term.beq o o' && Term.beqL as bs
  | .eq a b, .eq a' b' => Term.beq a a' && Term.beq b b'
  | .member a b, .member a' b' => Term.beq a a' && Term.beq b b'
  | .subclass a b, .subclass a' b' => Term.beq a a' && Term.beq b b'
  | .list as ts, .list bs us => Term.beqL as bs && Term.beqL ts us
  | .external a, .external b => Term.beq a b
  | _, _ => false
def Term.beqL : List Term → List Term → Bool
  | [], [] => true
  | a :: as, b :: bs => Term.beq a b && Term.beqL as bs
  | _, _ => false
end
instance : BEq Term := ⟨Term.beq⟩

mutual
theorem Term.beq_refl : ∀ t : Term, Term.beq t t = true
  | .var a => by simp [Term.beq]
  | .const a => by simp [Term.beq]
  | .nm a => by simp [Term.beq]
  | .pos f as => by simp [Term.beq, Term.beq_refl f, Term.beqL_refl as]
  | .named f as => by simp [Term.beq, Term.beq_refl f, Term.beqL_refl as]
  | .slot k v => by simp [Term.beq, Term.beq_refl k, Term.beq_refl v]
  | .frame o as => by simp [Term.beq, Term.beq_refl o, Term.beqL_refl as]
  | .eq a b => by simp [Term.beq, Term.beq_refl a, Term.beq_refl b]
  | .member a b => by simp [Term.beq, Term.beq_refl a, Term.beq_refl b]
  | .subclass a b => by simp [Term.beq, Term.beq_refl a, Term.beq_refl b]
  | .list as ts => by simp [Term.beq, Term.beqL_refl as, Term.beqL_refl ts]
  | .external a => by simp [Term.beq, Term.beq_refl a]
theorem Term.beqL_refl : ∀ l : List Term, Term.beqL l l = true
  | [] => by simp [Term.beqL]
  | a :: as => by simp [Term.beqL, Term.beq_refl a, Term.beqL_refl as]
end

mutual
/-- Simultaneous substitution of terms for variables. -/
def Term.subst (σ : String → Term) : Term → Term
  | .var v => σ v
  | .const c => .const c
  | .nm n => .nm n
  | .pos f as => .pos (f.subst σ) (Term.substL σ as)
  | .named f as => .named (f.subst σ) (Term.substL σ as)
  | .slot k v => .slot (k.subst σ) (v.subst σ)
  | .frame o as => .frame (o.subst σ) (Term.substL σ as)
  | .eq a b => .eq (a.subst σ) (b.subst σ)
  | .member a b => .member (a.subst σ) (b.subst σ)
  | .subclass a b => .subclass (a.subst σ) (b.subst σ)
  | .list as ts => .list (Term.substL σ as) (Term.substL σ ts)
  | .external t => .external (t.subst σ)
def Term.substL (σ : String → Term) : List Term → List Term
  | [] => []
  | t :: ts => t.subst σ :: Term.substL σ ts
end

mutual
/-- Variables of a term, with repetitions, in order of occurrence. -/
def Term.vars : Term → List String
  | .var v => [v]
  | .const _ => []
  | .nm _ => []
  | .pos f as => f.vars ++ Term.varsL as
  | .named f as => f.vars ++ Term.varsL as
  | .slot k v => k.vars ++ v.vars
  | .frame o as => o.vars ++ Term.varsL as
  | .eq a b => a.vars ++ b.vars
  | .member a b => a.vars ++ b.vars
  | .subclass a b => a.vars ++ b.vars
  | .list as ts => Term.varsL as ++ Term.varsL ts
  | .external t => t.vars
def Term.varsL : List Term → List String
  | [] => []
  | t :: ts => t.vars ++ Term.varsL ts
end

/-- Appendix 6: "(?X1 ... ?Xn; τ)". -/
structure Schema where
  vars : List String
  term : Term

/-- Appendix 6 as written: "τ is a positional or a named-argument term". -/
def Term.isSchemaTerm : Term → Bool
  | .pos _ _ => true
  | .named _ _ => true
  | _ => false

/-- The more general τ of RIF-FLD (its own examples in Appendix 6 use frames):
    positional, named-argument, frame, equality, classification terms. -/
def Term.isSchemaTermFLD : Term → Bool
  | .pos _ _ => true
  | .named _ _ => true
  | .frame _ _ => true
  | .eq _ _ => true
  | .member _ _ => true
  | .subclass _ _ => true
  | _ => false

/-- Appendix 6: "?X1 ... ?Xn is a list of all distinct variables that occur in τ". -/
def Schema.varsOk (s : Schema) : Bool :=
  s.vars.eraseDups.length == s.vars.length &&
  s.term.vars.all (· ∈ s.vars) && s.vars.all (· ∈ s.term.vars)

/-- Definition (Schema for external term), literal reading. -/
def Schema.wf (s : Schema) : Bool := s.term.isSchemaTerm && s.varsOk
/-- Same with RIF-FLD's more general τ. -/
def Schema.wfFLD (s : Schema) : Bool := s.term.isSchemaTermFLD && s.varsOk

/-- "A term t is an instantiation of an external schema (?X1 ... ?Xn; τ) iff t can be obtained
    from τ by a simultaneous substitution ?X1/s1 ... ?Xn/sn". -/
def Schema.InstOf (s : Schema) (t : Term) : Prop := ∃ σ : String → Term, t = s.term.subst σ

/-- "The names of the variables in an external schema are immaterial, but their order is
    important": two schemas are indistinguishable iff renaming the i-th variable to a fixed
    name `i` gives the same term. -/
def Schema.canonTerm (s : Schema) : Term :=
  s.term.subst (fun v => .var ("#" ++ toString (s.vars.idxOf v)))
def Schema.equiv (s t : Schema) : Bool :=
  s.vars.length == t.vars.length && s.canonTerm == t.canonTerm

theorem Schema.equiv_refl (s : Schema) : s.equiv s = true := by
  simp [Schema.equiv, BEq.beq, Term.beq_refl]

/-- Definition (Coherent set of external schemas): "there is no term, t, that is an
    instantiation of two distinct schemas in the set". -/
def Coherent (S : List Schema) : Prop :=
  ∀ t, ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁.InstOf t → s₂.InstOf t → s₁.equiv s₂ = true

/-- Sec. 3.1: a built-in named `f` (an IRI) with `n` arguments has the schema
    `( ?X1 ... ?Xn; f(?X1 ... ?Xn) )`. -/
def builtinSchema (f : String) (n : Nat) : Schema :=
  let xs := (List.range n).map (fun i => "X" ++ toString (i + 1))
  ⟨xs, .pos (.const ⟨f, Dt.rifNs ++ "iri"⟩) (xs.map Term.var)⟩

/-- `External(f(t1 ... tn))` for a built-in `f` (Sec. 3.1). -/
def externalCall (f : String) (args : List Term) : Term :=
  .external (.pos (.const ⟨f, Dt.rifNs ++ "iri"⟩) args)

end Owl2Verify.SemWeb.Full.RifDtb
