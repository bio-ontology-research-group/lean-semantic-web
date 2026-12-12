/-!
  Owl2Verify.SemWeb.Full.Dol.Syntax

  OMG Distributed Ontology, Model and Specification Language (DOL) 1.0 (formal/18-10-xx,
  PDF of version 1.0 dated 2018, https://www.omg.org/spec/DOL/1.0/PDF): the abstract syntax of
  clause 9 (9.3 documents, 9.4 networks, 9.5 OMS, 9.6 OMS mappings) as Lean inductive types,
  following the MOF metaclasses and the constructor-based EBNF of annex K.

  * `BasicOMS` and `NativeDocument` are "language and serialization specific" (9.3.2, 9.5.2):
    they are kept as verbatim text; their meaning is a parameter of the semantics.
  * Identifiers are `IRI`s: full IRIs or CURIEs (9.7); expansion is in `Lexical`.
  * The abstract `ConservativityStrength` enumeration (9.5.2) and the mapping of the concrete
    `%...` annotations to it.
  * Well-formedness restrictions stated in prose (OCL constraints that are not printed in the
    document are reconstructed from the concrete grammar, see the coverage file).
-/

namespace Owl2Verify.SemWeb.Full.Dol

/-! ## 9.7 Identifiers -/

/-- 9.7.4 `IRI ::= '<' FullIRI '>' | CURIE`; K.6 `IRI ::= FullIRI | CurieIRI`.
    A CURIE is `[Prefix] Reference`; `pfx = none` is the "no prefix" CURIE. -/
inductive IRI where
  | full (s : String)
  | curie (pfx : Option String) (ref : String)
  deriving DecidableEq, Repr, Inhabited

/-! ## 9.3 Documents -/

/-- 9.3.2.1 `Qualification ::= LanguageQualification | LogicQualification | SyntaxQualification`. -/
inductive Qualification where
  /-- `'language' LanguageRef` -/
  | language (ref : IRI)
  /-- `'logic' LogicRef` -/
  | logic (ref : IRI)
  /-- `'serialization' SyntaxRef` -/
  | serialization (ref : IRI)
  deriving DecidableEq, Repr

/-- 9.3.2.1 `Separators ::= 'separators' SeparatorString SeparatorString`
    (K.2: `LibraryOMSSeparator OMSSymbolSeparator`). -/
structure Separators where
  libraryOMS : String
  omsSymbol : String
  deriving DecidableEq, Repr

/-- 9.3.2.1 `PrefixBinding ::= BoundPrefix IRIBoundToPrefix [Separators]`;
    `BoundPrefix ::= ':' | Prefix`: `pfx = none` is the colon, i.e. the empty ("no") prefix. -/
structure PrefixBinding where
  pfx : Option String
  iri : String
  separators : Option Separators := none
  deriving DecidableEq, Repr

/-- 9.3.2.1 `PrefixMap ::= '%prefix(' PrefixBinding* ')%'`. -/
abbrev PrefixMap := List PrefixBinding

/-! ## 9.5 OMS -/

/-- 9.5.2 `BasicOMS ::= <language and serialization specific>`: verbatim text. `braced`
    records whether it was written as `'{' BasicOMS '}'` (needed when it uses DOL keywords). -/
structure BasicOMS where
  text : String
  braced : Bool := true
  deriving DecidableEq, Repr

/-- 9.5.2 `ClosureType ::= 'minimize' | 'closed-world' | 'maximize' | 'free' | 'cofree'`
    (abstract syntax K.4: `closed-world` is translated to `minimize`). -/
inductive ClosureType where
  | minimize | maximize | free | cofree
  deriving DecidableEq, Repr

/-- 9.5.2, K.4 `RemovalKind ::= keep | remove` (concrete `select`/`reject`, `extract`/`remove`,
    `keep`/`forget`, `reveal`/`hide`). -/
inductive RemovalKind where
  | keep | remove
  deriving DecidableEq, Repr

/-- K.4 `ConservativityStrength`: the abstract enumeration (9.5.2 "the MOF abstract syntax
    subsumes all these elements ... under the enumeration class ConservativityStrength"). -/
inductive ConservativityStrength where
  | consequenceConservative
  | modelConservative
  | notConsequenceConservative
  | notModelConservative
  | implied
  | monomorphic
  | weakDefinitional
  | definitional
  deriving DecidableEq, Repr

/-- 9.5.2 the concrete conservativity annotations (`Conservative`, `ConservativityStrength`,
    `ExtConservativityStrength`). -/
inductive ConsAnnot where
  | cons | ccons | mcons | notccons | notmcons | consistent | inconsistent
  | satisfiable | unsatisfiable | mono | wdef | def_ | implied
  deriving DecidableEq, Repr

/-- 9.5.2 the concrete keyword of each annotation. -/
def ConsAnnot.keyword : ConsAnnot → String
  | .cons => "%cons" | .ccons => "%ccons" | .mcons => "%mcons"
  | .notccons => "%notccons" | .notmcons => "%notmcons" | .consistent => "%consistent"
  | .inconsistent => "%inconsistent" | .satisfiable => "%satisfiable"
  | .unsatisfiable => "%unsatisfiable" | .mono => "%mono" | .wdef => "%wdef"
  | .def_ => "%def" | .implied => "%implied"

/-- 9.5.2 "both %satisfiable, %cons and %mcons are translated to model-conservative, both
    %consistent and %ccons are translated to consequence-conservative, both %unsatisfiable and
    %notmcons are translated to not-model-conservative, both %inconsistent and %notccons are
    translated to not-consequence-conservative". -/
def ConsAnnot.toAbstract : ConsAnnot → ConservativityStrength
  | .satisfiable | .cons | .mcons => .modelConservative
  | .consistent | .ccons => .consequenceConservative
  | .unsatisfiable | .notmcons => .notModelConservative
  | .inconsistent | .notccons => .notConsequenceConservative
  | .mono => .monomorphic
  | .wdef => .weakDefinitional
  | .def_ => .definitional
  | .implied => .implied

/-- 9.5.2 `Conservative ::= '%cons' | '%ccons' | '%mcons' | '%notccons' | '%notmcons' |
    '%consistent' | '%inconsistent' | '%satisfiable' | '%unsatisfiable'`. -/
def ConsAnnot.isConservative : ConsAnnot → Bool
  | .mono | .wdef | .def_ | .implied => false
  | _ => true

/-- 9.5.2 `ConservativityStrength ::= Conservative | '%mono' | '%wdef' | '%def'`. -/
def ConsAnnot.isStrength (a : ConsAnnot) : Bool := a != .implied

/-- 9.5.2 `ExtConservativityStrength ::= ConservativityStrength | '%implied'`. -/
def ConsAnnot.isExtStrength (_ : ConsAnnot) : Bool := true

/-- The abstract values reachable from `Conservative` (used for interpretations and
    conservative-extension definitions, 9.6.2). -/
def ConservativityStrength.isConservative : ConservativityStrength → Bool
  | .consequenceConservative | .modelConservative | .notConsequenceConservative
  | .notModelConservative => true
  | _ => false

/-- K.4 `OMSLanguageTranslation ::= NamedTranslation | DefaultTranslation`;
    9.5.2 `OMSLanguageTranslation ::= OMSLanguageTranslationRef | '->' LoLaRef`. -/
inductive LangTrans where
  | named (ref : IRI)
  | default_ (target : IRI)
  deriving DecidableEq, Repr

/-- 9.5.2 `GeneralSymbolMapItem ::= Symbol | SymbolMapItem`, `SymbolMapItem ::= Symbol '|->' Symbol`. -/
inductive GSymMapItem where
  | sym (s : IRI)
  | map (src tgt : IRI)
  deriving DecidableEq, Repr

/-- The source symbol of a general symbol map item. -/
def GSymMapItem.source : GSymMapItem → IRI
  | .sym s => s
  | .map s _ => s

/-- The target symbol of a general symbol map item. -/
def GSymMapItem.target : GSymMapItem → IRI
  | .sym s => s
  | .map _ t => t

/-- 9.5.2 `ClosableOMS ::= BasicOMS | '{' BasicOMS '}' | OMSRef [ImportName]`. -/
inductive ClosableOMS where
  | basic (b : BasicOMS)
  | ref (omsRef : IRI) (importName : Option IRI)
  deriving DecidableEq, Repr

/-- 9.5.2 `ExtendingOMS ::= ClosableOMS | RelativeClosureOMS`,
    `RelativeClosureOMS ::= ClosureType '{' ClosableOMS '}'`. -/
inductive ExtendingOMS where
  | closable (c : ClosableOMS)
  | relClosure (t : ClosureType) (c : ClosableOMS)
  deriving DecidableEq, Repr

/-- 9.5.2 `BasicOMSOrSymbolList ::= '{' BasicOMS '}' | SymbolList`. -/
inductive BasicOrSyms where
  | basic (b : BasicOMS)
  | syms (l : List IRI)
  deriving DecidableEq, Repr

/-- 9.4.2 `NetworkElement ::= [Id ':'] ElementRef`. -/
structure NetworkElement where
  id : Option String
  ref : IRI
  deriving DecidableEq, Repr

/-- 9.4.2 `ExcludedElement ::= PathReference | ElementRef`, `PathReference ::= IRI '->' IRI`. -/
inductive ExcludedElement where
  | path (a b : IRI)
  | ref (r : IRI)
  deriving DecidableEq, Repr

/-- 9.4.2 `Network ::= NetworkElements [ExcludedElements]`. -/
structure Network where
  elements : List NetworkElement
  excluded : List ExcludedElement := []
  deriving DecidableEq, Repr

/-- 9.5.1 / K.4 `OMS` with one constructor per subclass: `ExtendingOMS`, `ClosureOMS`,
    `TranslationOMS`, `ReductionOMS`, `ExtractionOMS`, `ApproximationOMS`, `FilteringOMS`,
    `UnionOMS`, `ExtensionOMS`, `QualifiedOMS`, `CombinationOMS`. (`ApplicationOMS` belongs to
    the informative annex L and is omitted.) -/
inductive OMS where
  /-- `ExtendingOMS` -/
  | extending (e : ExtendingOMS)
  /-- `OMS Closure`, `Closure ::= ClosureType CircMin [CircVars]` -/
  | closure (o : OMS) (t : ClosureType) (circMin : List IRI) (circVars : List IRI)
  /-- `OMS OMSTranslation`, `'with' LanguageTranslation* SymbolMap | 'with' LanguageTranslation+` -/
  | translation (o : OMS) (trans : List LangTrans) (smap : List GSymMapItem)
  /-- `OMS Reduction`: `'hide' LogicReduction* SymbolList | 'hide' LogicReduction+`
      (kind `remove`) or `'reveal' SymbolList` (kind `keep`) -/
  | reduction (o : OMS) (kind : RemovalKind) (trans : List LangTrans) (syms : List IRI)
  /-- `OMS Extraction`: `'extract'` (keep) / `'remove'` (remove) `InterfaceSignature` -/
  | extraction (o : OMS) (kind : RemovalKind) (iface : List IRI)
  /-- `OMS Approximation`: `'forget'` (remove) / `'keep'` (keep) `InterfaceSignature`
      `['keep' LogicRef]`, or `'keep' LogicRef` alone -/
  | approximation (o : OMS) (kind : RemovalKind) (iface : Option (List IRI)) (logic : Option IRI)
  /-- `OMS Filtering`: `RemovalKind BasicOMSOrSymbolList` (`'select'` keep, `'reject'` remove) -/
  | filtering (o : OMS) (kind : RemovalKind) (arg : BasicOrSyms)
  /-- `OMS 'and' [ConservativityStrength] OMS` -/
  | union (o1 : OMS) (cs : Option ConservativityStrength) (o2 : OMS)
  /-- `OMS 'then' ExtensionOMS`, `ExtensionOMS ::= [ExtConservativityStrength] [ExtensionName]
      ExtendingOMS` -/
  | extension (o : OMS) (cs : Option ConservativityStrength) (name : Option IRI) (e : ExtendingOMS)
  /-- `Qualification* ':' GroupOMS` -/
  | qualified (qs : List Qualification) (o : OMS)
  /-- `'combine' NetworkElements [ExcludeExtensions]` -/
  | combination (n : Network)
  deriving Repr

/-- 9.5.2 `OMSkeyword ::= 'ontology' | 'onto' | 'specification' | 'spec' | 'model' | 'oms'`. -/
inductive OMSKeyword where
  | ontology | onto | specification | spec | model | oms
  deriving DecidableEq, Repr

/-- 9.5.2 `OMSDefinition ::= OMSkeyword OMSName '=' [ConservativityStrength] OMS 'end'`. -/
structure OMSDefinition where
  keyword : OMSKeyword := .oms
  name : IRI
  cs : Option ConservativityStrength
  oms : OMS
  deriving Repr

/-! ## 9.4 Networks -/

/-- 9.4.2 `NetworkDefinition ::= 'network' NetworkName '=' [ConservativityStrength] Network`. -/
structure NetworkDefinition where
  name : IRI
  cs : Option ConservativityStrength
  network : Network
  deriving DecidableEq, Repr

/-! ## 9.6 OMS mappings -/

/-- 9.6.2 `InterpretationKeyword ::= 'interpretation' | 'view' | 'refinement'`. -/
inductive InterpKeyword where
  | interpretation | view | refinement
  deriving DecidableEq, Repr

/-- 9.6.2 `OMSRefinementMap ::= LanguageTranslation [SymbolMap] | [LanguageTranslation] SymbolMap`
    and `NetworkRefinementMap ::= Refinement (',' Refinement)*` (K.5). -/
inductive Refinement where
  /-- `GroupOMS` (K.5 `RefinementOMS`) -/
  | oms (o : OMS)
  /-- `NetworkName` (K.5 `RefinementNetwork`) -/
  | network (n : IRI)
  /-- `Refinement 'refined' ['via' OMSRefinementMap] 'to' Refinement` (`SimpleOMSRefinement`) -/
  | omsRefined (r1 : Refinement) (trans : Option LangTrans) (smap : Option (List GSymMapItem))
      (r2 : Refinement)
  /-- `Refinement 'refined' 'via' NetworkRefinementMap 'to' Refinement`
      (`SimpleNetworkRefinement`) -/
  | netRefined (r1 : Refinement) (maps : List Refinement) (r2 : Refinement)
  /-- `Refinement 'interpreted' [RefMap] 'by' Refinement` (concrete syntax only; no semantics
      is given, see the coverage file) -/
  | interpreted (r1 : Refinement) (trans : Option LangTrans) (smap : Option (List GSymMapItem))
      (r2 : Refinement)
  deriving Repr

/-- 9.6.2 `InlineInterpretation ::= InterpretationKeyword InterpretationName [Conservative] ':'
    InterpretationType ['=' LanguageTranslation* [SymbolMap]] 'end'`,
    `InterpretationType ::= GroupOMS 'to' GroupOMS`. -/
structure InterpretationDefinition where
  keyword : InterpKeyword := .interpretation
  name : IRI
  cs : Option ConservativityStrength
  source : OMS
  target : OMS
  trans : List LangTrans
  smap : Option (List GSymMapItem)
  deriving Repr

/-- 9.6.2 `EntailmentType ::= OMSOMSEntailment | NetworkOMSEntailment | NetworkNetworkEntailment`. -/
inductive EntailmentType where
  /-- `GroupOMS 'entails' GroupOMS` -/
  | omsOms (premise conclusion : OMS)
  /-- `OMSName 'in' Network 'entails' GroupOMS` -/
  | networkOms (omsName : IRI) (n : Network) (conclusion : OMS)
  /-- `Network 'entails' Network` -/
  | networkNetwork (premise conclusion : Network)
  deriving Repr

/-- 9.6.2 `EquivalenceType ::= OMSEquivalence | NetworkEquivalence`. -/
inductive EquivalenceType where
  /-- `GroupOMS '<->' GroupOMS ['=' OMS]` -/
  | oms (o1 o2 : OMS) (mediating : Option OMS)
  /-- `Network '<->' Network ['=' Network]` -/
  | network (n1 n2 : Network) (mediating : Option Network)
  deriving Repr

/-- 9.6.2 `StandardRelation ::= '>' | '<' | '=' | '%' | 'ni' | 'in'`, K.5 `StandardRelationValues`. -/
inductive StdRelation where
  | subsumes | isSubsumed | equivalent | incompatible | hasInstance | instanceOf
  deriving DecidableEq, Repr

/-- 9.6.2 `Relation ::= RelationReference | StandardRelation`. -/
inductive Relation where
  | std (r : StdRelation)
  | ref (iri : IRI)
  deriving DecidableEq, Repr

/-- 9.6.2 `Confidence ::= Double`, `Double ::= < a number ∈ [0, 1] >`: represented exactly as the
    decimal `num / 10^scale` (binary floating point is not modelled). -/
structure Confidence where
  num : Nat
  scale : Nat
  deriving DecidableEq, Repr

/-- The confidence value is in `[0, 1]`. -/
def Confidence.inRange (c : Confidence) : Bool := c.num ≤ 10 ^ c.scale

/-- The confidence value equals `1`. -/
def Confidence.isOne (c : Confidence) : Bool := c.num == 10 ^ c.scale

/-- The confidence value `1` (the default, 4.4 "when c is omitted, it defaults to 1"). -/
def Confidence.one : Confidence := ⟨1, 0⟩

/-- 9.6.2 `Correspondence ::= CorrespondenceBlock | SingleCorrespondence | DefaultCorrespondence`. -/
inductive Correspondence where
  /-- `'*'` -/
  | default_
  /-- `'relation' [Relation] [Confidence] '{' Correspondence (',' Correspondence)* '}'` -/
  | block (rel : Option Relation) (conf : Option Confidence) (cs : List Correspondence)
  /-- `Symbol [Relation] [Confidence] GeneralizedTerm [CorrespondenceId]` -/
  | single (sym : IRI) (rel : Option Relation) (conf : Option Confidence) (term : IRI)
      (id : Option IRI)
  deriving Repr

/-- 9.6.2 `AlignmentCardinality ::= '1' | '?' | '+' | '*'` (K.5: injective-and-total,
    injective, total, neither-injective-nor-total). -/
inductive AlignmentCardinality where
  | one | opt | plus | star
  deriving DecidableEq, Repr

/-- 9.6.2 `AlignmentSemantics ::= 'SingleDomain' | 'GlobalDomain' | 'ContextualizedDomain'`. -/
inductive AlignmentSemantics where
  | singleDomain | globalDomain | contextualizedDomain
  deriving DecidableEq, Repr

/-- 9.6.2 `AlignmentDefinition`. -/
structure AlignmentDefinition where
  name : IRI
  card : Option (AlignmentCardinality × AlignmentCardinality)
  source : OMS
  target : OMS
  correspondences : List Correspondence
  semantics : Option AlignmentSemantics
  deriving Repr

/-- 9.6.2 `ConservativeExtensionDefinition ::= 'cons-ext' ConservativeExtensionName [Conservative]
    ':' ConservativeExtensionType 'for' InterfaceSignature`,
    `ConservativeExtensionType ::= GroupOMS 'of' GroupOMS` (module `of` whole, 9.6.1). -/
structure ConsExtDefinition where
  name : IRI
  cs : Option ConservativityStrength
  module : OMS
  whole : OMS
  iface : List IRI
  deriving Repr

/-- 9.6.2 `MappingDefinition` (with `InterpretationDefinition ::= InlineInterpretation |
    RefinementDefinition`). -/
inductive MappingDefinition where
  | interpretation (d : InterpretationDefinition)
  /-- `InterpretationKeyword InterpretationName '=' Refinement 'end'` -/
  | refinement (keyword : InterpKeyword) (name : IRI) (r : Refinement)
  /-- `'entailment' EntailmentName '=' EntailmentType 'end'` -/
  | entailment (name : IRI) (t : EntailmentType)
  /-- `'equivalence' EquivalenceName ':' EquivalenceType 'end'` -/
  | equivalence (name : IRI) (t : EquivalenceType)
  | consExt (d : ConsExtDefinition)
  | alignment (d : AlignmentDefinition)
  deriving Repr

/-- 9.3.2.1 `Definition ::= OMSDefinition | NetworkDefinition | MappingDefinition`. -/
inductive Definition where
  | oms (d : OMSDefinition)
  | network (d : NetworkDefinition)
  | mapping (d : MappingDefinition)
  deriving Repr

/-- 9.3.2.1 `LibraryItem ::= LibraryImport | Definition | Qualification`. -/
inductive LibraryItem where
  /-- `'import' LibraryName` -/
  | import_ (name : IRI)
  | definition (d : Definition)
  | qualification (q : Qualification)
  deriving Repr

/-- 9.3.2.1 `DOLLibrary ::= [PrefixMap] 'library' LibraryName Qualification LibraryItem*`. -/
structure DOLLibrary where
  prefixMap : Option PrefixMap
  name : IRI
  qualification : Qualification
  items : List LibraryItem
  deriving Repr

/-- 9.3.2.1 `NativeDocument ::= <language and serialization specific>`: the document's IRI,
    the extension of the file containing it (10.3.1 uses it to determine language, logic and
    serialization) and its verbatim content. -/
structure NativeDocument where
  iri : String
  fileExtension : String
  content : String
  deriving DecidableEq, Repr

/-- 9.3.2.1 `Document ::= DOLLibrary | NativeDocument`. -/
inductive Document where
  | library (l : DOLLibrary)
  | native (d : NativeDocument)
  deriving Repr

/-! ## Well-formedness conditions stated in prose -/

/-- 9.5.1 "Note that an ExtendingOMS used in an extension must not be an OMSReference." -/
def ExtendingOMS.okInExtension : ExtendingOMS → Bool
  | .closable (.ref _ _) => false
  | _ => true

/-- 9.6.1 "Mapping a non-logical symbol twice is an error": no source symbol occurs as the source
    of two symbol map items. -/
def symbolMapNoDouble : List GSymMapItem → Bool
  | [] => true
  | i :: is => !(is.any fun j => j.source == i.source) && symbolMapNoDouble is

/-- 9.6.2 `Double ::= < a number ∈ [0, 1] >` for every confidence in a correspondence. -/
def Correspondence.confOk : Correspondence → Bool
  | .default_ => true
  | .block _ c cs => (c.map Confidence.inRange).getD true && confOkList cs
  | .single _ _ c _ _ => (c.map Confidence.inRange).getD true
where
  confOkList : List Correspondence → Bool
    | [] => true
    | c :: cs => c.confOk && confOkList cs

/-- 9.6.1 user-defined relations "must be prefixed with
    http://www.omg.org/spec/DOL/correspondences/" (checked on the expanded IRI). -/
def correspondencePrefix : String := "http://www.omg.org/spec/DOL/correspondences/"

/-- Every OMS inside a well-formed OMS satisfies the prose restrictions of 9.5.1: extensions are
    not OMS references, and the conservativity strengths in each position are those that the
    concrete grammar admits (`and` takes `ConservativityStrength`, not `%implied`). -/
def OMS.wf : OMS → Bool
  | .extending _ => true
  | .closure o _ circ _ => o.wf && !circ.isEmpty
  | .translation o trans smap => o.wf && (!smap.isEmpty || !trans.isEmpty) && symbolMapNoDouble smap
  | .reduction o k trans syms =>
      o.wf && (match k with
               | .remove => !syms.isEmpty || !trans.isEmpty
               | .keep => trans.isEmpty && !syms.isEmpty)
  | .extraction o _ iface => o.wf && !iface.isEmpty
  | .approximation o _ iface lg => o.wf && (iface.isSome || lg.isSome)
  | .filtering o _ _ => o.wf
  | .union o1 cs o2 => o1.wf && o2.wf && cs != some .implied
  | .extension o _ _ e => o.wf && e.okInExtension
  | .qualified _ o => o.wf
  | .combination n => !n.elements.isEmpty

/-- 9.5.2 `OMSDefinition ::= ... [ConservativityStrength] ...`: `%implied` is not allowed. -/
def OMSDefinition.wf (d : OMSDefinition) : Bool := d.cs != some .implied && d.oms.wf

/-- 9.6.2 interpretations and conservative-extension definitions take only `[Conservative]`. -/
def InterpretationDefinition.wf (d : InterpretationDefinition) : Bool :=
  (d.cs.map ConservativityStrength.isConservative).getD true && d.source.wf && d.target.wf &&
    (d.smap.map symbolMapNoDouble).getD true

end Owl2Verify.SemWeb.Full.Dol
