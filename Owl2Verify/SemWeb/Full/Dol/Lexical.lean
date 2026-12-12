import Owl2Verify.SemWeb.Full.Dol.Syntax
/-!
  Owl2Verify.SemWeb.Full.Dol.Lexical

  DOL 1.0, clause 9.7 (identifiers: IRIs, CURIEs, prefix maps, the mapping of identifiers in
  basic OMS to IRIs) and clause 9.8 (lexical symbols: keywords and key signs).

  * `expandCurie`: the CURIE mechanism of 9.7.2 (RDFa Core 1.1 CURIEs with the DOL changes: no
    "default prefix", a "no prefix" binding whose absence triggers the context-sensitive expansion
    with the separators, default `//`; later bindings take precedence).
  * `iriOfIdLiteral` transcribes the pseudo-code of 9.7.3 as printed; `iriOfId` is the evident
    intent (see Observation in the coverage file: as printed the `while` loop is followed by an
    unconditional `return an error`).
  * The grammar of full IRIs (NR11, RFC 3987) is delegated: `isAbsoluteIRI` checks only the
    scheme, and `isReferenceChar` approximates `Reference` (9.7.4).
-/

namespace Owl2Verify.SemWeb.Full.Dol

/-! ## Character classes (simplified, ASCII) -/

/-- `Letter` (9.4.2 `Id ::= Letter LetterOrDigit*`), ASCII letters. -/
def isLetter (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

/-- `LetterOrDigit`. -/
def isLetterOrDigit (c : Char) : Bool := isLetter c || ('0' ≤ c && c ≤ '9')

/-- 9.4.2 `Id ::= Letter LetterOrDigit*`. -/
def isId (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isLetter c && cs.all isLetterOrDigit

/-- `NCName` (NR15, section 3), ASCII approximation: a letter or `_`, then letters, digits,
    `.`, `-`, `_`. -/
def isNCName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (isLetter c || c == '_') &&
      cs.all fun d => isLetterOrDigit d || d == '.' || d == '-' || d == '_'

/-- Characters admitted in a `Reference` (9.7.4: `Path [Query] [Fragment]` from NR11),
    approximated: no white space and none of `<>"{}|\^`. -/
def isReferenceChar (c : Char) : Bool :=
  !(c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '<' || c == '>' || c == '"' ||
    c == '{' || c == '}' || c == '|' || c == '\\' || c == '^' || c == '`')

/-- An absolute IRI (NR11) — only `scheme ":"` is checked: a letter followed by letters, digits,
    `+`, `-`, `.`, then a colon. -/
def isAbsoluteIRI (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs =>
    isLetter c &&
      (match cs.span fun d => isLetterOrDigit d || d == '+' || d == '-' || d == '.' with
       | (_, ':' :: _) => true
       | _ => false)

/-! ## 9.8.1 Keywords and key signs -/

/-- 9.8.1.1 the reserved keywords, as listed in the table. -/
def keywords : List String :=
  ["alignment", "along", "assuming", "and", "closed-world", "cofree", "combine", "cons-ext",
   "end", "entails", "entailment", "equivalence", "excluding", "extract", "free", "hide",
   "import", "in", "for", "forget", "interpretation", "keep", "language", "library", "logic",
   "maximize", "minimize", "model", "network", "ni", "of", "oms", "onto", "ontology",
   "refined", "refinement", "reject", "relation", "remove", "result", "reveal", "select",
   "separators", "serialization", "spec", "specification", "substitution", "then", "to",
   "translation", "using", "vars", "via", "view", "where", "with",
   "%cons", "%ccons", "%complete", "%consistent", "%def", "%implied", "%inconsistent",
   "%mcons", "%mono", "%notccons", "%notmcons", "%prefix", "%wdef"]

/-- 9.8.1.1 "Keywords are always written lowercase". -/
theorem keywords_lowercase : keywords.all (fun k => k.toList.all fun c => !('A' ≤ c && c ≤ 'Z'))
    = true := by decide

/-- A string is a reserved keyword. -/
def isKeyword (s : String) : Bool := keywords.contains s

/-- 9.8.1.2 Table 2 "Key Signs": sign, code point, Basic Latin substitute. -/
def keySigns : List (String × Nat × Option String) :=
  [("{", 0x7B, none), ("}", 0x7D, none), (":", 0x3A, none), ("=", 0x3D, none),
   (",", 0x2C, none), ("↦", 0x21A6, some "|->"), ("→", 0x2192, some "->")]

/-- The key signs in their Basic Latin form. -/
def keySignsLatin : List String := keySigns.map fun (s, _, sub) => sub.getD s

/-- 9.8.1.2 key signs "are not available for use as complete identifiers". -/
def isKeySign (s : String) : Bool := keySigns.any fun (k, _, sub) => s == k || sub == some s

/-! ## 9.7.2 CURIEs and prefix maps -/

/-- 9.7.4 `CURIE ::= MaybeEmptyCURIE - ...`, `MaybeEmptyCURIE ::= [Prefix] RefWithoutComma`,
    `RefWithoutComma ::= Reference - StringWithComma`: the reference has no comma; "In a CURIE
    without a prefix, the reference part is not allowed to match any of the keywords". -/
def IRI.wellFormed : IRI → Bool
  | .full s => isAbsoluteIRI s
  | .curie (some p) r => isNCName p && r.toList.all isReferenceChar && !r.toList.contains ','
  | .curie none r => r.toList.all isReferenceChar && !r.toList.contains ',' && !isKeyword r &&
      !r.isEmpty

/-- 9.7.2 "Bindings in a prefix map are evaluated from left to right. ... the later binding takes
    precedence": the last binding of `p` (`none` = the "no prefix" `:` binding). -/
def PrefixMap.lookup (pm : PrefixMap) (p : Option String) : Option String :=
  pm.foldl (fun acc b => if b.pfx == p then some b.iri else acc) none

/-- The separators declared in a prefix map (last declaration wins), defaulting to `//`
    (9.7.2 "both default to //"). -/
def PrefixMap.separators (pm : PrefixMap) : Separators :=
  pm.foldl (fun acc b => b.separators.getD acc) ⟨"//", "//"⟩

/-- 9.7.2 "DOL does not allow binding a relative IRI to a prefix". -/
def PrefixMap.wellFormed (pm : PrefixMap) : Bool :=
  pm.all fun b => isAbsoluteIRI b.iri && (b.pfx.map isNCName).getD true

/-- The context of an unbound "no prefix" CURIE (9.7.2): inside a structured OMS the DOL
    library IRI is prepended, inside a basic OMS the current OMS IRI. -/
inductive CurieContext where
  | structured (libraryIRI : String)
  | basic (libraryIRI omsName : String)
  deriving DecidableEq, Repr

/-- 9.7.2 CURIE expansion: concatenation of the bound IRI and the reference; for the "no prefix"
    without explicit binding, the context-sensitive mechanism with the declared separators.
    `none` when a prefix has no in-scope binding (the CURIE is not valid). -/
def expandCurie (pm : PrefixMap) (ctx : CurieContext) : IRI → Option String
  | .full s => some s
  | .curie (some p) r => (pm.lookup (some p)).map (· ++ r)
  | .curie none r =>
    match pm.lookup none with
    | some i => some (i ++ r)
    | none =>
      let sep := pm.separators
      match ctx with
      | .structured lib => some (lib ++ sep.libraryOMS ++ r)
      | .basic lib oms => some (lib ++ sep.libraryOMS ++ oms ++ sep.omsSymbol ++ r)

/-- The example of 9.7.2: `lang:OWL2` expands to `http://purl.net/DOL/languages/OWL2`. -/
def mereologyPrefixes : PrefixMap :=
  [⟨none, "http://www.example.org/mereology#", none⟩,
   ⟨some "owl", "http://www.w3.org/2002/07/owl#", none⟩,
   ⟨some "lang", "http://purl.net/DOL/languages/", none⟩,
   ⟨some "ser", "http://purl.net/DOL/serializations/", none⟩,
   ⟨some "log", "http://purl.net/DOL/logics/", none⟩,
   ⟨some "trans", "http://purl.net/DOL/translations/", none⟩]

theorem curie_example :
    expandCurie mereologyPrefixes (.structured "http://x") (.curie (some "lang") "OWL2") =
      some "http://purl.net/DOL/languages/OWL2" := by decide

/-- "If there is no explicit declaration for the no prefix, it ... prepends the DOL library IRI":
    the default separator `//`. -/
theorem curie_noPrefix_default :
    expandCurie [] (.structured "http://ex.org/lib") (.curie none "Onto") =
      some "http://ex.org/lib//Onto" := by decide

/-- "the later binding takes precedence". -/
theorem prefix_later_wins :
    PrefixMap.lookup [⟨some "a", "http://one/", none⟩, ⟨some "a", "http://two/", none⟩] (some "a")
      = some "http://two/" := by decide

/-! ## 9.7.3 Mapping identifiers in basic OMS to IRIs -/

/-- What the algorithm of 9.7.3 needs to know about the serialization `S` of a basic OMS `O`:
    whether an identifier "represents a full IRI according to the specification of S", the
    redefined prefix/reference separator of its declaration of DOL-conformance (2.3), whether it
    forbids prefixed CURIEs, and the prefix bindings made inside `O` ("O binds p to an IRI pi
    according to the specification of S"). -/
structure SerIdInfo where
  isFullIRI : String → Bool
  separator : Option Char
  forbidsPrefixed : Bool
  localBinding : Option String → Option String

/-- Split `id` against the pattern `[NCName, sep], Reference`: a non-empty NCName before the first
    `sep` gives a prefix, otherwise the whole identifier is the reference. -/
def matchCurie (sep : Option Char) (id : String) : Option (Option String × String) :=
  let okRef (r : List Char) : Bool := r.all isReferenceChar
  match sep with
  | none => if okRef id.toList then some (none, id) else none
  | some c =>
    match id.toList.span (· != c) with
    | (pn, _ :: rest) =>
      if isNCName (String.ofList pn) && okRef rest then some (some (String.ofList pn), String.ofList rest)
      else if okRef id.toList then some (none, id) else none
    | (_, []) => if okRef id.toList then some (none, id) else none

/-- The separator chosen by 9.7.3: `cs` if redefined, undefined if S forbids prefixed CURIEs,
    otherwise `:`. -/
def SerIdInfo.sep (S : SerIdInfo) : Option Char :=
  match S.separator with
  | some c => some c
  | none => if S.forbidsPrefixed then none else some ':'

/-- The innermost-first search through the enclosing prefix maps of the DOL library `D`. -/
def searchPrefixMaps : List PrefixMap → Option String → Option String
  | [], _ => none
  | P :: Ps, p => match P.lookup p with
    | some pi => some pi
    | none => searchPrefixMaps Ps p

/-- 9.7.3 as printed: after the `while` loop over the enclosing prefix maps, the next statement is
    `return an error`, executed whether or not the loop found a binding (`break` leaves only the
    loop). `maps` lists the prefix maps of `D` from the innermost outwards. -/
def iriOfIdLiteral (S : SerIdInfo) (maps : List PrefixMap) (id : String) : Option String :=
  if S.isFullIRI id then some id
  else
    match matchCurie S.sep id with
    | none => none
    | some (pn, ref) =>
      match S.localBinding pn with
      | some nsi => some (nsi ++ ref)
      | none =>
        let _found := searchPrefixMaps maps pn
        none

/-- 9.7.3 with the evident intent: the error is returned only if no enclosing prefix map binds
    the prefix. -/
def iriOfId (S : SerIdInfo) (maps : List PrefixMap) (id : String) : Option String :=
  if S.isFullIRI id then some id
  else
    match matchCurie S.sep id with
    | none => none
    | some (pn, ref) =>
      match S.localBinding pn with
      | some nsi => some (nsi ++ ref)
      | none => (searchPrefixMaps maps pn).map (· ++ ref)

/-- As printed, the algorithm of 9.7.3 never uses a prefix map of the DOL library: whenever the
    basic OMS does not itself bind the prefix, the result is an error. -/
theorem iriOfIdLiteral_ignores_library (S : SerIdInfo) (maps : List PrefixMap) (id : String)
    (hfull : S.isFullIRI id = false) (pn : Option String) (ref : String)
    (hm : matchCurie S.sep id = some (pn, ref)) (hl : S.localBinding pn = none) :
    iriOfIdLiteral S maps id = none := by
  simp [iriOfIdLiteral, hfull, hm, hl]

/-- A plain text serialization with no own prefixes and the standard `:` separator. -/
def plainSer : SerIdInfo :=
  ⟨fun s => s.startsWith "http://", none, false, fun _ => none⟩

/-- The prefix map of 9.7.2 resolves the identifier `owl:Thing` in a basic OMS under the intended
    reading, but not under the printed one. -/
theorem iriOfId_example :
    iriOfId plainSer [mereologyPrefixes] "owl:Thing" = some "http://www.w3.org/2002/07/owl#Thing"
    ∧ iriOfIdLiteral plainSer [mereologyPrefixes] "owl:Thing" = none := by decide +kernel

/-- 9.7.3: an unprefixed identifier uses the "no prefix" binding. -/
theorem iriOfId_noPrefix :
    iriOfId plainSer [mereologyPrefixes] "isPartOf" =
      some "http://www.example.org/mereology#isPartOf" := by decide +kernel

/-! ## Facts about the keyword list -/

/-- The grammar keywords `interpreted` and `by` (9.6.2 `Refinement 'interpreted' [RefMap] 'by'
    Refinement`) and the annotations `%satisfiable`, `%unsatisfiable` (9.5.2 `Conservative`) are
    not in the reserved list of 9.8.1.1; neither is `combine`'s partner `excluding`... which is. -/
theorem unreserved_grammar_keywords :
    isKeyword "interpreted" = false ∧ isKeyword "by" = false ∧
    isKeyword "%satisfiable" = false ∧ isKeyword "%unsatisfiable" = false ∧
    isKeyword "excluding" = true := by decide

/-- The alignment-semantics keywords of 9.6.2 are capitalised (`SingleDomain`, ...), contrary to
    "Keywords are always written lowercase", and are not reserved. -/
theorem alignment_keywords_not_reserved :
    isKeyword "SingleDomain" = false ∧ isKeyword "GlobalDomain" = false ∧
    isKeyword "ContextualizedDomain" = false := by decide

/-- The CURIE `end` without prefix is not a well-formed identifier (9.7.4). -/
theorem keyword_not_curie : (IRI.curie none "end").wellFormed = false := by decide

/-- 9.4.2 `Id ::= Letter LetterOrDigit*`: the network element identifiers `1`, `2` used in the
    examples of annex M.7 are not `Id`s. -/
theorem annexM7_ids_not_Id : isId "1" = false ∧ isId "a1" = true := by decide

end Owl2Verify.SemWeb.Full.Dol
