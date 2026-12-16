import Owl2Verify.SemWeb.Full.Dol.Conformance
/-!
  Owl2Verify.SemWeb.Full.Dol.Gaps

  DOL 1.0, items of clauses 2, 9 and 10 that the other parts left simplified:

  * 2.2.1 Figure 2.1 for both kinds of logic translation, and the preservation of structuring
    semantics and of comments by language translations;
  * 2.3 the prefixed-CURIE level with a redefined separator character;
  * 2.6 conformant static analyzers (simple and full); stripping DOL identifier annotations from
    embedded fragments (text and XML serializations);
  * 9.6.1 the coverage requirement on interpretation symbol maps;
  * 9.7.1, 9.7.4, 9.8 IRIs, CURIEs, `Letter`, `LetterOrDigit`, `Id` and `NCName` over explicit
    arguments for the other standards (NR11 = RFC 3987, NR15 = Namespaces in XML, NR17 = the
    Universal Character Set);
  * 9.9 identifier injection into XML, text and standoff serializations;
  * 10.3 inclusive institutions without the decidability fields (they are supplied classically);
  * 10.3.1.3 library imports: more import depth never changes a defined result.
-/

namespace Owl2Verify.SemWeb.Full.Dol

/-! ## 2.2.1 Language translations -/

/-- 2.2.1 Figure 2.1 for a language translation based on an institution morphism
    `μ : I1 → I2`: the signature of the translated abstract syntax is `Φ` of the source signature,
    and a sentence belongs to the translated theory exactly when its `α`-image (a source
    sentence) belongs to the source theory. A morphism maps sentences from `I2` back to `I1`, so
    "following both possible paths from L1 to I2" can only compare signatures forwards and
    sentences backwards (Observation 25). -/
def LangTransCommutesMor {A1 A2 : Type} {I1 I2 : Institution} (L1 : LogicalAspect A1)
    (L2 : LogicalAspect A2) (h1 : L1.whole = I1) (h2 : L2.whole = I2) (t : A1 → A2)
    (μ : InstMorphism I1 I2) : Prop :=
  ∀ a, let T1 : I1.Theory := h1 ▸ L1.toTheory a
       let T2 : I2.Theory := h2 ▸ L2.toTheory (t a)
       ∃ e : T2.sig = μ.Φ T1.sig, ∀ ψ, T2.ax ψ ↔ T1.ax (μ.α T1.sig (e ▸ ψ))

/-- 2.2.1 "A language translation from language L1 (based on institution I1) to language L2
    (based on institution I2) is conforming with DOL if it is based on a logic translation such
    that the following diagram commutes": for either kind of logic translation. -/
def LangTransConforms {A1 A2 : Type} {I1 I2 : Institution} (L1 : LogicalAspect A1)
    (L2 : LogicalAspect A2) (h1 : L1.whole = I1) (h2 : L2.whole = I2) (t : A1 → A2) :
    LogicTranslation I1 I2 → Prop
  | .comorphism ρ => LangTransCommutes L1 L2 h1 h2 t ρ
  | .morphism μ => LangTransCommutesMor L1 L2 h1 h2 t μ

/-- 2.2.1 "Language translations may also translate the structuring language aspect, in this
    case, they shall preserve the semantics of the structuring language aspect": the semantics
    of the translated structure is the translation of the semantics. `transSem` is the effect
    of the underlying logic translation on structured semantics. -/
def PreservesStructuring {St1 St2 R1 R2 : Type} (sem1 : St1 → R1) (sem2 : St2 → R2)
    (t : St1 → St2) (transSem : R1 → R2) : Prop :=
  ∀ s, sem2 (t s) = transSem (sem1 s)

/-- 2.2.1 "language translations should preserve comments and annotations. All comments
    attached to a sentence (or symbol) in the source should be attached to its translation in the
    target (if there are more than one sentences (respectively symbols) expressing the
    translation, to at least one of them)". `tr s` lists the target items expressing the
    translation of the source item `s`; `c1`, `c2` give the attached comments and annotations. -/
def PreservesComments {S1 S2 : Type} (c1 : S1 → List String) (c2 : S2 → List String)
    (tr : S1 → List S2) : Prop :=
  ∀ s c, c ∈ c1 s → tr s ≠ [] → ∃ s' ∈ tr s, c ∈ c2 s'

/-- A one-to-one translation that copies comments preserves them. -/
theorem preservesComments_copy {S1 S2 : Type} (c1 : S1 → List String) (f : S1 → S2)
    (c2 : S2 → List String) (h : ∀ s, c2 (f s) = c1 s) :
    PreservesComments c1 c2 (fun s => [f s]) := by
  intro s c hc _
  exact ⟨f s, List.mem_singleton_self _, by rw [h]; exact hc⟩

/-- A translation that drops the comments does not preserve them. -/
theorem preservesComments_drop :
    ¬ PreservesComments (S1 := Unit) (S2 := Unit) (fun _ => ["c"]) (fun _ => []) (fun _ => [()]) := by
  intro h
  obtain ⟨_, _, hc⟩ := h () "c" (List.mem_singleton_self _) (by simp)
  simp at hc

/-! ## 9.7.1, 9.7.4, 9.8 Identifiers over the other standards -/

/-- NR11 (RFC 3987): the productions DOL uses. -/
structure Rfc3987 where
  /-- `IRI` (absolute, possibly with fragment) -/
  isIRI : String → Bool
  isIpathAbsolute : String → Bool
  isIpathRootless : String → Bool
  isIpathEmpty : String → Bool
  isIquery : String → Bool
  isIfragment : String → Bool

/-- NR15 (Namespaces in XML, section 3): `NCName`. -/
structure XmlNames where
  isNCName : String → Bool

/-- NR17 (the Universal Character Set): the letter and digit classes. The text uses `Letter`
    and `LetterOrDigit` (9.4.2 `Id ::= Letter LetterOrDigit*`) without defining them; they are
    taken from the character standard named in 9.8 (Observation 27). -/
structure UcsClasses where
  isLetter : Char → Bool
  isDigit : Char → Bool

/-- 9.4.2 `LetterOrDigit`. -/
def UcsClasses.isLetterOrDigit (U : UcsClasses) (c : Char) : Bool := U.isLetter c || U.isDigit c

/-- 9.4.2 `Id ::= Letter LetterOrDigit*`. -/
def UcsClasses.isId (U : UcsClasses) (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => U.isLetter c && cs.all U.isLetterOrDigit

/-- 9.7.4 `Reference ::= Path [Query] [Fragment]`, `Path ::= ipath-absolute | ipath-rootless |
    ipath-empty`, `Query ::= '?' iquery`, `Fragment ::= '#' ifragment`. The path ends at the
    first `?` or `#` (none of the path productions contains them); the query, if any, runs to the
    first `#` (iquery contains no `#`). -/
def isReference (R : Rfc3987) (s : String) : Bool :=
  let cs := s.toList
  let (path, rest) := cs.span fun c => c != '?' && c != '#'
  let pathOk := R.isIpathAbsolute (String.ofList path) || R.isIpathRootless (String.ofList path) ||
    R.isIpathEmpty (String.ofList path)
  let (q, rest') : Option (List Char) × List Char := match rest with
    | '?' :: r => let (a, b) := r.span (· != '#'); (some a, b)
    | r => (none, r)
  let qOk := match q with
    | some a => R.isIquery (String.ofList a)
    | none => true
  let fOk := match rest' with
    | [] => true
    | '#' :: f => R.isIfragment (String.ofList f)
    | _ => false
  pathOk && qOk && fOk

/-- 9.7.4 `RefWithoutComma ::= Reference - StringWithComma`. -/
def isRefWithoutComma (R : Rfc3987) (s : String) : Bool :=
  isReference R s && !s.toList.contains ','

/-- All ways of reading a string as `[Prefix] RefWithoutComma` with `Prefix ::= NCName ':'`: the
    no-prefix reading and one reading per `:` whose left part is an NCName. -/
def curieReadings (R : Rfc3987) (X : XmlNames) (s : String) : List (Option String × String) :=
  let cs := s.toList
  let noPfx : List (Option String × String) := if isRefWithoutComma R s then [(none, s)] else []
  let idxs := (List.range cs.length).filter fun i => cs[i]? == some ':'
  noPfx ++ idxs.filterMap fun i =>
    let p := String.ofList (cs.take i)
    let r := String.ofList (cs.drop (i + 1))
    if X.isNCName p && isRefWithoutComma R r then some (some p, r) else none

/-- 9.7.4 `CURIE ::= MaybeEmptyCURIE -` (the empty string excluded), `MaybeEmptyCURIE ::=
    [Prefix] RefWithoutComma`, and "In a CURIE without a prefix, the reference part is not allowed
    to match any of the keywords of the DOL syntax". -/
def isCURIE (R : Rfc3987) (X : XmlNames) (s : String) : Bool :=
  !s.isEmpty && (curieReadings R X s).any fun
    | (none, r) => !isKeyword r
    | (some _, _) => true

/-- 9.7.4 `IRI ::= '<' FullIRI '>' | CURIE` with `FullIRI ::= < an IRI as defined in NR11 >`;
    9.7.1 "DOL requires the use of IRIs for identification per NR11 ... does not allow relative
    IRIs": a full IRI must match the (absolute) `IRI` production of NR11. -/
def isIRIText (R : Rfc3987) (X : XmlNames) (s : String) : Bool :=
  match s.toList with
  | '<' :: rest =>
    match rest.reverse with
    | '>' :: inner => R.isIRI (String.ofList inner.reverse)
    | _ => false
  | _ => isCURIE R X s

/-- 9.7.1 / 9.7.4 well-formedness of an abstract IRI: a full IRI matches NR11's `IRI`, a CURIE
    matches the CURIE grammar (`curie none r` is the no-prefix CURIE `r`). -/
def IRI.wellFormedP (R : Rfc3987) (X : XmlNames) : IRI → Bool
  | .full s => R.isIRI s
  | .curie none r => isCURIE R X r && (curieReadings R X r).contains (none, r)
  | .curie (some p) r => X.isNCName p && isRefWithoutComma R r

/-- A test instance of NR11 and NR15 for the checks below (ASCII approximations: a rootless path is
    a non-empty run of reference characters not starting with `/`; an NCName as in `Lexical`).
    It is used only for examples, never inside a definition. -/
def asciiRfc3987 : Rfc3987 where
  isIRI := isAbsoluteIRI
  isIpathAbsolute := fun s => match s.toList with
    | '/' :: r => r.all isReferenceChar | _ => false
  isIpathRootless := fun s => match s.toList with
    | [] => false | '/' :: _ => false | r => r.all isReferenceChar
  isIpathEmpty := fun s => s.isEmpty
  isIquery := fun s => s.toList.all isReferenceChar
  isIfragment := fun s => s.toList.all isReferenceChar

def asciiXmlNames : XmlNames := ⟨isNCName⟩

/-- 9.7.4: a string with a `:` after an NCName is both a prefixed CURIE and, since `ipath-rootless`
    admits `:` in its segments, a CURIE without a prefix (Observation 28). -/
theorem curie_two_readings :
    curieReadings asciiRfc3987 asciiXmlNames "ex:A" = [(none, "ex:A"), (some "ex", "A")] := by
  decide +kernel

/-- A no-prefix CURIE must not be a keyword; a prefixed one may have a keyword as reference. -/
theorem curie_keyword : isCURIE asciiRfc3987 asciiXmlNames "end" = false ∧
    isCURIE asciiRfc3987 asciiXmlNames "ex:end" = true ∧
    isIRIText asciiRfc3987 asciiXmlNames "<http://example.org/a>" = true ∧
    isIRIText asciiRfc3987 asciiXmlNames "a,b" = false := by
  decide +kernel

/-- 9.8 `NCName` per NR15 (the argument), compared with the ASCII check of `Lexical`. -/
def isNCNameP (X : XmlNames) (s : String) : Bool := X.isNCName s

/-! ## 2.3 Prefixed CURIE conformance with a redefined separator -/

/-- 2.3 a declaration of prefixed-CURIE conformance: "a declaration of DOL-conformance of a
    serialization may redefine the separator character to a character different from :", and
    "is not required to support CURIEs with no prefix". -/
structure PrefixedCurieDecl where
  sep : Char := ':'
  noPrefixAllowed : Bool

/-- The readings of an identifier as `prefix sep reference` with the declared separator. -/
def sepCurieReadings (R : Rfc3987) (X : XmlNames) (sep : Char) (s : String) :
    List (Option String × String) :=
  let cs := s.toList
  let noPfx : List (Option String × String) := if isRefWithoutComma R s then [(none, s)] else []
  let idxs := (List.range cs.length).filter fun i => cs[i]? == some sep
  noPfx ++ idxs.filterMap fun i =>
    let p := String.ofList (cs.take i)
    let r := String.ofList (cs.drop (i + 1))
    if X.isNCName p && isRefWithoutComma R r then some (some p, r) else none

/-- 2.3 "Prefixed CURIE conformance: The given serialization allows non-logical symbol identifiers
    to have the syntactic form of a CURIE, or any subset of the CURIE grammar that allows named
    prefixes (prefix:reference ...)": every identifier the serialization accepts has a reading
    with the declared separator, prefixed, or without prefix if the declaration permits it. -/
def PrefixedCurieConforms (R : Rfc3987) (X : XmlNames) (d : PrefixedCurieDecl)
    (ids : List String) : Bool :=
  ids.all fun s => (sepCurieReadings R X d.sep s).any fun
    | (none, r) => d.noPrefixAllowed && !isKeyword r
    | (some _, _) => true

/-- 2.3 with the separator redefined to `#`. -/
theorem prefixed_curie_sep :
    PrefixedCurieConforms asciiRfc3987 asciiXmlNames ⟨'#', false⟩ ["ex#A", "ex#B"] = true ∧
    PrefixedCurieConforms asciiRfc3987 asciiXmlNames ⟨'#', false⟩ ["A"] = false ∧
    PrefixedCurieConforms asciiRfc3987 asciiXmlNames ⟨'#', true⟩ ["A"] = true := by
  decide +kernel

/-- 2.3 "Non-prefixed names only: The given serialization only supports CURIEs with no prefix, or
    any subset of the grammar of the REFERENCE nonterminal". -/
def NonPrefixedOnlyP (R : Rfc3987) (ids : List String) : Bool :=
  ids.all fun s => isRefWithoutComma R s && !isKeyword s

/-! ## 2.6 Static analyzers -/

section Analyzer
variable {H : HetLogicEnv} (P : HetParams H)

/-- Whether an OMS involves a network (`combine`), excluded from "simple analysis". -/
def OMS.usesNetwork : OMS → Bool
  | .extending _ => false
  | .closure o _ _ _ => o.usesNetwork
  | .translation o _ _ => o.usesNetwork
  | .reduction o _ _ _ => o.usesNetwork
  | .extraction o _ _ => o.usesNetwork
  | .approximation o _ _ _ => o.usesNetwork
  | .filtering o _ _ => o.usesNetwork
  | .union o1 _ o2 => o1.usesNetwork || o2.usesNetwork
  | .extension o _ _ _ => o.usesNetwork
  | .qualified _ o => o.usesNetwork
  | .combination _ => true

/-- 2.6 "a static analyzer is DOL-conformant if it can compute the logic and the signature of an
    OMS according to the semantics defined in section 10 ... simple analysis: static analysis of
    DOL excluding networks and alignments". -/
def SimpleAnalyzer (an : GEnv H → OMS → Option (SigP H)) : Prop :=
  ∀ Γ o, o.usesNetwork = false → an Γ o = (semOMS P Γ o).map (·.sem.sp)

/-- 2.6 "full analysis: static analysis of full DOL". -/
def FullAnalyzer (an : GEnv H → OMS → Option (SigP H)) : Prop :=
  ∀ Γ o, an Γ o = (semOMS P Γ o).map (·.sem.sp)

/-- The semantics itself is a full analyzer, and a full analyzer is a simple one. -/
theorem semOMS_fullAnalyzer : FullAnalyzer P (fun Γ o => (semOMS P Γ o).map (·.sem.sp)) :=
  fun _ _ => rfl

theorem FullAnalyzer.simple {an : GEnv H → OMS → Option (SigP H)} (h : FullAnalyzer P an) :
    SimpleAnalyzer P an := fun Γ o _ => h Γ o

/-! ## 9.6.1 Coverage of interpretation symbol maps -/

/-- 9.6.1 "A symbol map in an interpretation is required to cover all non-logical symbols of the
    source OMS": each symbol of the source signature is the source of some item of the map. -/
def SymbolMapCovers (Γ : GEnv H) (l : H.Logic) (S : (H.inst l).Sig) (smap : List GSymMapItem) :
    Prop :=
  ∀ s, (H.incl l).syms S s → ∃ it ∈ smap, semSymbol P Γ l S it.source = some s

/-- 9.6.1 "Mapping a non-logical symbol twice is an error": no two items with the same source. -/
def InterpretationDefinition.mapOK (Γ : GEnv H) (l : H.Logic) (S : (H.inst l).Sig)
    (d : InterpretationDefinition) : Prop :=
  SymbolMapCovers P Γ l S (d.smap.getD []) ∧ symbolMapNoDouble (d.smap.getD []) = true

end Analyzer

/-! ## 9.9 Identifier injection; 2.6 stripping DOL annotations -/

/-- The DOL XML namespace (2.3 XML conformance 3b, 9.9). -/
def dolXmlNs : String := "http://www.omg.org/spec/DOL/1.0/xml"

/-- `owl:sameAs` (9.9 XML conformance 1). -/
def owlSameAs : String := "http://www.w3.org/2002/07/owl#sameAs"

/-- An XML attribute with its namespace. -/
structure XAttr where
  ns : String
  name : String
  value : String
  deriving DecidableEq, Repr

/-- An element of an XML serialization (NR4) with the annotations of XML conformance 3a
    (predicate, object). -/
inductive XNode where
  | elem (ns name : String) (attrs : List XAttr) (annots : List (String × String))
      (children : List XNode)
  | text (s : String)
  deriving Repr

/-- The values of the three alternative identifier fields of an element (9.9 XML conformance
    1-3): `owl:sameAs` annotations, the `dol:id` attribute, a `dol:id` first child element (its
    text, if it is exactly one text node; otherwise `none`). -/
def XNode.idFields : XNode → List (List (Option String))
  | .elem _ _ attrs annots children =>
    let a := (annots.filter (·.1 == owlSameAs)).map fun p => some p.2
    let b := (attrs.filter fun x => x.ns == dolXmlNs && x.name == "id").map fun x => some x.value
    let c : List (Option String) := match children with
      | .elem ns nm _ _ cs :: _ =>
        if ns == dolXmlNs && nm == "id" then
          [match cs with | [.text t] => some t | _ => none]
        else []
      | _ => []
    [a, b, c].filter (!·.isEmpty)
  | .text _ => []

/-- 9.9 XML conformance: the injected identifier of an element. "It is a DOL syntax error if 1) an
    owl:sameAs annotation or a dol:id attribute or child element is present and its value is not,
    or cannot be interpreted, as a full IRI, or if 2) more than one of these three alternative
    fields (annotation, attribute or child element) is present on an element." `interp` is the
    serialization's way of "interpreting the value of the predicate as a full IRI" (2.3 XML
    conformance 3a), `R` is NR11. -/
def XNode.injectedId (R : Rfc3987) (interp : String → Option String) (e : XNode) :
    Except String (Option String) :=
  match e.idFields with
  | [] => .ok none
  | [[some v]] =>
    match interp v with
    | some i => if R.isIRI i then .ok (some i) else .error "not a full IRI"
    | none => .error "not a full IRI"
  | [_] => .error "identifier field without a single value"
  | _ => .error "more than one identifier field"

/-- 9.9 Text conformance: the comment syntax of the serialization. `percent` means "the language
    uses the % character to introduce comments". -/
structure TextComments where
  percent : Bool
  /-- the comment delimiters of a language with a different comment syntax -/
  openC : String
  closeC : String

/-- 9.9 "The complete comment shall read %(I)% if the language uses the % character to introduce
    comments, where I is the identifier IRI. If the language uses a different comment syntax, the
    content of the comment shall start with %(I)%". -/
def TextComments.idComment (c : TextComments) (I : String) : String :=
  if c.percent then "%(" ++ I ++ ")%" else c.openC ++ "%(" ++ I ++ ")%" ++ c.closeC

/-- A piece of an embedded fragment in a text serialization: code or a comment (its content). -/
inductive TextPiece where
  | code (s : String)
  | comment (content : String)
  deriving DecidableEq, Repr

/-- 9.9 whether a comment carries an identifier: for `%`-languages the complete comment is
    `%(I)%`; otherwise its content starts with `%(I)%`, possibly preceded by whitespace. -/
def TextComments.idOf (c : TextComments) : String → Option String := fun content =>
  let cs := if c.percent then content.toList else content.toList.dropWhile Char.isWhitespace
  match cs with
  | '%' :: '(' :: rest =>
    let (i, r) := rest.span (· != ')')
    match r with
    | ')' :: '%' :: tail => if c.percent && !tail.isEmpty then none else some (String.ofList i)
    | _ => none
  | _ => none

/-- 9.9 "Identifiers are added by inserting a special comment immediately after the structural OMS
    element to be annotated, or, if this is not allowed and no ambiguity arises from inserting the
    comment before the structural element, by doing the latter." `pos` is the index of the
    structural element; `afterAllowed` and `beforeUnambiguous` are properties of the OMS language's
    serialization. -/
def injectText (c : TextComments) (afterAllowed beforeUnambiguous : Bool) (ps : List TextPiece)
    (pos : Nat) (I : String) : Option (List TextPiece) :=
  let cm := TextPiece.comment (if c.percent then "%(" ++ I ++ ")%" else "%(" ++ I ++ ")%")
  if afterAllowed then some (ps.take (pos + 1) ++ cm :: ps.drop (pos + 1))
  else if beforeUnambiguous then some (ps.take pos ++ cm :: ps.drop pos)
  else none

/-- 2.6 "DOL-aware applications also shall be able to strip DOL annotations from embedded
    fragments in other OMS languages": in a text serialization, the identifier comments. -/
def stripText (c : TextComments) (ps : List TextPiece) : List TextPiece :=
  ps.filter fun | .comment k => (c.idOf k).isNone | .code _ => true

/-- 2.6 stripping in an XML serialization: the `owl:sameAs` annotations, `dol:id` attributes and
    `dol:id` child elements, at every element. -/
def stripXml : XNode → XNode
  | .elem ns nm attrs annots children =>
    .elem ns nm (attrs.filter fun x => !(x.ns == dolXmlNs && x.name == "id"))
      (annots.filter (·.1 != owlSameAs)) (stripXmlList children)
  | .text s => .text s
where
  stripXmlList : List XNode → List XNode
  | [] => []
  | .elem ns nm attrs annots cs :: rest =>
    if ns == dolXmlNs && nm == "id" then stripXmlList rest
    else .elem ns nm (attrs.filter fun x => !(x.ns == dolXmlNs && x.name == "id"))
      (annots.filter (·.1 != owlSameAs)) (stripXmlList cs) :: stripXmlList rest
  | .text s :: rest => .text s :: stripXmlList rest

/-- A text serialization using `%` comments. -/
def percentComments : TextComments := ⟨true, "", ""⟩

/-- Injecting an identifier after the first element and stripping it again gives the fragment
    back. -/
theorem inject_strip :
    ((injectText percentComments true false [.code "Class: A", .code "Class: B"] 0
      "http://example.org/a").map (stripText percentComments)) =
      some [.code "Class: A", .code "Class: B"] := by decide

/-- A comment that is not an identifier is kept. -/
theorem strip_keeps_comment :
    stripText percentComments [.comment "% engine model"] = [.comment "% engine model"] := by decide

/-- 9.9 Standoff markup conformance: the fragment identifier scheme used to point into a
    serialization: NR12 (RFC 5147, text/plain) or NR13 (XPointer). -/
inductive FragmentScheme where
  | rfc5147 | xpointer
  deriving DecidableEq, Repr

/-- 9.9 "If the given OMS serialization conforms with the text/plain media type ... but not with
    XML, NR12 shall be used ... If the serialization conforms with XML as per requirement 2, one of
    NR12 or XPointer (NR13) shall be used." -/
def standoffSchemeOK (isText isXml : Bool) (s : FragmentScheme) : Bool :=
  if isXml then true else isText && s == .rfc5147

/-- NR12 line fragment (`#line=n`), the example of 9.9: `cars.omn#line=27`. -/
def rfc5147Line (doc : String) (n : Nat) : String := doc ++ "#line=" ++ toString n

theorem standoff_example : rfc5147Line "cars.omn" 27 = "cars.omn#line=27" ∧
    standoffSchemeOK true false .rfc5147 = true ∧ standoffSchemeOK true false .xpointer = false := by
  decide

/-! ## 10.3 Inclusive institutions without decidability -/

/-- 10.3 the requirements on an institution of a heterogeneous logical environment, exactly as in
    `Inclusive` but without decidability of signature equality and inclusion, which the text does
    not require. -/
structure InclusiveCore (I : Institution) where
  incl : I.Sig → I.Sig → Prop
  incl_refl : ∀ A, incl A A
  incl_trans : ∀ {A B C}, incl A B → incl B C → incl A C
  incl_antisymm : ∀ {A B}, incl A B → incl B A → A = B
  inclMor : {A B : I.Sig} → incl A B → I.Mor A B
  inclMor_refl : ∀ A, inclMor (incl_refl A) = I.idM A
  inclMor_trans : ∀ {A B C} (h1 : incl A B) (h2 : incl B C),
    inclMor (incl_trans h1 h2) = I.compM (inclMor h1) (inclMor h2)
  empty : I.Sig
  empty_least : ∀ A, incl empty A
  emptyMor_unique : ∀ {A} (f g : I.Mor empty A), f = g
  inter : I.Sig → I.Sig → I.Sig
  inter_lb1 : ∀ A B, incl (inter A B) A
  inter_lb2 : ∀ A B, incl (inter A B) B
  inter_glb : ∀ {A B C}, incl C A → incl C B → incl C (inter A B)
  union : I.Sig → I.Sig → I.Sig
  union_ub1 : ∀ A B, incl A (union A B)
  union_ub2 : ∀ A B, incl B (union A B)
  union_lub : ∀ {A B C}, incl A C → incl B C → incl (union A B) C
  senIncl_inj : ∀ {A B} (h : incl A B) (φ ψ : I.Sen A),
    I.senMap (inclMor h) φ = I.senMap (inclMor h) ψ → φ = ψ
  diff : I.Sig → I.Sig → I.Sig
  diff_sub : ∀ A B, incl (diff A B) A
  diff_disj : ∀ A B, inter (diff A B) B = empty
  diff_greatest : ∀ {A B C}, incl C A → inter C B = empty → incl C (diff A B)
  Sym : Type
  decSym : DecidableEq Sym
  syms : I.Sig → Sym → Prop
  symMap : {A B : I.Sig} → I.Mor A B → Sym → Sym
  symMap_mem : ∀ {A B} (σ : I.Mor A B) s, syms A s → syms B (symMap σ s)
  syms_incl : ∀ {A B} (_ : incl A B) s, syms A s → syms B s
  symMap_incl : ∀ {A B} (h : incl A B) s, syms A s → symMap (inclMor h) s = s
  symMap_faithful : ∀ {A B} (f g : I.Mor A B), (∀ s, syms A s → symMap f s = symMap g s) → f = g

/-- Every inclusive institution in the sense of the text is one of `Inclusive`: decidability is
    supplied classically, so the two extra fields of `Inclusive` restrict nothing. -/
noncomputable def InclusiveCore.toInclusive {I : Institution} (X : InclusiveCore I) : Inclusive I :=
  { X with
    decSig := fun _ _ => Classical.propDecidable _
    decIncl := fun _ _ => Classical.propDecidable _ }

/-- Forgetting the decidability fields. -/
def Inclusive.toCore {I : Institution} (X : Inclusive I) : InclusiveCore I := { X with }

theorem InclusiveCore.toInclusive_toCore {I : Institution} (X : InclusiveCore I) :
    X.toInclusive.toCore = X := rfl

/-- The decidability fields carry no information: any two choices agree. -/
theorem Inclusive.dec_unique {I : Institution} (X Y : Inclusive I) (h : X.toCore = Y.toCore) :
    X = Y := by
  cases X; cases Y
  simp only [Inclusive.toCore] at h
  cases h
  congr 1 <;> exact Subsingleton.elim _ _

/-! ## 10.3.1.3 Import depth -/

section Fuel
variable {H : HetLogicEnv} (P : HetParams H)

theorem foldlM_option_mono {α β : Type} (f g : β → α → Option β)
    (h : ∀ b a r, f b a = some r → g b a = some r) :
    ∀ (l : List α) (b r : β), l.foldlM f b = some r → l.foldlM g b = some r
  | [], b, r, e => by simpa using e
  | a :: l, b, r, e => by
    simp only [List.foldlM_cons] at e ⊢
    cases hf : f b a with
    | none => rw [hf] at e; simp at e
    | some b' =>
      rw [hf] at e
      rw [h b a b' hf]
      exact foldlM_option_mono f g h l b' r e

/-- 10.3.1.3 the import recursion of `semDocument` carries an import depth; a larger depth
    never changes a defined result, so `DocDefined` (some depth) is the semantics of the text for
    every library whose imports are well-founded (a cyclic import has no semantics in either). -/
theorem semDocument_succ : ∀ (n : Nat) (d : Document) (r : GEnv H × Prop),
    semDocument P n d = some r → semDocument P (n + 1) d = some r
  | 0, _, _, e => by simp [semDocument] at e
  | n + 1, .native d, r, e => by simpa [semDocument] using e
  | n + 1, .library lib, r, e => by
    simp only [semDocument] at e ⊢
    cases hq : semQual (GEnv.empty H |>.withPrefix (lib.prefixMap.getD [])) lib.qualification with
    | none => rw [hq] at e; simp at e
    | some Γ2 =>
      rw [hq] at e
      simp only [Option.bind_eq_bind, Option.bind_some] at e ⊢
      refine foldlM_option_mono _ _ ?_ _ _ _ e
      intro acc item r' hr
      cases item with
      | import_ nm =>
        simp only at hr ⊢
        cases h1 : acc.1.resolve nm with
        | none => rw [h1] at hr; simp at hr
        | some iri =>
          rw [h1] at hr; simp only [Option.bind_some] at hr ⊢
          cases h2 : P.fetch iri with
          | none => rw [h2] at hr; simp at hr
          | some doc =>
            rw [h2] at hr; simp only [Option.bind_some] at hr ⊢
            cases h3 : semDocument P n doc with
            | none => rw [h3] at hr; simp at hr
            | some x =>
              rw [h3] at hr
              rw [semDocument_succ n doc x h3]
              exact hr
      | definition d => exact hr
      | qualification q => exact hr

theorem semDocument_mono (n m : Nat) (h : n ≤ m) (d : Document) (r : GEnv H × Prop)
    (e : semDocument P n d = some r) : semDocument P m d = some r := by
  induction h with
  | refl => exact e
  | step _ ih => exact semDocument_succ P _ d r ih

end Fuel

end Owl2Verify.SemWeb.Full.Dol
