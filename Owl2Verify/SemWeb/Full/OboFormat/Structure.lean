import Owl2Verify.SemWeb.Full.OboFormat.Parser

/-!
# OBO Flat File Format 1.4: structural constraints on abstract documents (§4)

"These structural constraints hold on an abstract OBO Document - the result of parsing a physical
OBO document file" (§4).  The processing order used here: parse; combine frames with the same
identifier (§4.1.1); assign namespaces and the ontology tag (§4.3); add the implicit header
clauses (§4.4.1, §5.9.1); check the constraints (§4.1, §4.2, §4.4 cardinality).  The header
macros (§4.4.2) produce the clauses of a separate bridge document.
-/

namespace Owl2Verify.SemWeb.Full.OboFormat

open Gram (LexParams defaultLex)

/-! ## §4.1 Frame identifiers -/

/-- §4.1 "A document containing two frames of different types with the same id is illegal": the
identifiers used by frames of two different types. -/
def kindConflicts (fs : List Frame) : List Text :=
  dedup ((fs.filter fun f => fs.any fun g => g.id == f.id && g.kind != f.kind).map (·.id))

/-- §4.1: no identifier is used by frames of different types. -/
def noKindConflict (d : Doc) : Bool := (kindConflicts d.frames).isEmpty

/-! ## §4.1.1 Merging frames during parsing -/

/-- Add a clause to a set of clauses: "If two tag-values have identical tags and identical values,
they are considered a single tag-value."  Qualifiers of the two copies are united (the text does
not say what happens to them; Observation 16). -/
def addClause (c : Clause) : List Clause → List Clause
  | [] => [c]
  | d :: ds =>
    if d.tag == c.tag && d.vals == c.vals then
      { d with quals := dedup (d.quals ++ c.quals) } :: ds
    else d :: addClause c ds

/-- The set of clauses of a list (duplicates combined). -/
def clauseSet (cs : List Clause) : List Clause := cs.foldl (fun acc c => addClause c acc) []

/-- §4.1.1 "When two frames F1 and F2 are combined, the new frame F3 has a set of tag-values
consisting of the union of the set of tag-values from F1 and the set of tag-values from F2." -/
def combine (f g : Frame) : Frame := { f with clauses := clauseSet (f.clauses ++ g.clauses) }

/-- Insert a frame into a list of combined frames (frames of the same type and identifier are
combined; the first occurrence keeps its position). -/
def insertFrame (f : Frame) : List Frame → List Frame
  | [] => [{ f with clauses := clauseSet f.clauses }]
  | g :: gs => if g.id == f.id && g.kind == f.kind then combine g f :: gs else g :: insertFrame f gs

/-- §4.1.1 "If two frames have the same identifier, then they are combined." -/
def mergeFrames (fs : List Frame) : List Frame := fs.foldl (fun acc f => insertFrame f acc) []

/-- The frame of a given identifier in a list of (combined) frames: `Frame[A]` of §4.4.2. -/
def frameOf (fs : List Frame) (i : Text) : Option Frame := fs.find? (·.id == i)

/-- `TypedefFrames[Rel-ID]` (§5.1). -/
def typedefOf (fs : List Frame) (i : Text) : Option Frame :=
  fs.find? fun f => f.id == i && f.kind == .typedef

/-! ## §4.2 Typedef constraints -/

/-- §4.2 "If a Typedef frame has a clause is_metadata_tag(true), then that Typedef id may never be
used as a Rel-ID in an intersection_of clause." -/
def metadataTagOk (d : Doc) : Bool :=
  d.frames.all fun f =>
    (f.withTag (obo! "intersection_of")).all fun c =>
      match c.vals with
      | [.id r, .id _] =>
        match typedefOf d.frames r with
        | some t => !t.hasTrue (obo! "is_metadata_tag")
        | none => true
      | _ => true

/-! ## §4.3 OBO namespaces and ontology name -/

/-- §4.3 "any frame without a namespace is assigned the default-namespace, from the OBO Document
header.  If this is not specified, the Parser assigns a namespace arbitrarily" (the arbitrary
choice is the parameter `fallback`; "It is recommended this is equivalent to the URL or file path
from which the document was retrieved"). -/
def assignNamespaces (fallback : Text) (d : Doc) : Doc :=
  let ns := match (d.headerWithTag (obo! "default-namespace")).head? with
    | some c => (c.text1).getD fallback
    | none => fallback
  { d with frames := d.frames.map fun f =>
      if (f.withTag (obo! "namespace")).isEmpty then
        { f with clauses := f.clauses ++ [⟨obo! "namespace", [.id ns], []⟩] }
      else f }

/-- §4.3 "Every OBODoc should have an "ontology" tag ... If this is not specified, then the parser
should supply a default value.  This value should be derived from the URL of the source"
(parameter `fallback`). -/
def ensureOntology (fallback : Text) (d : Doc) : Doc :=
  if (d.headerWithTag (obo! "ontology")).isEmpty then
    { d with header := d.header ++ [⟨obo! "ontology", [.str fallback], []⟩] }
  else d

/-! ## §4.4.1 Implicit header macros and §5.9.1 implicit ID spaces -/

/-- §4.4.1 "Every OBO-Doc is automatically populated with two header clauses:
treat-xrefs-as-equivalent(RO), treat-xrefs-as-equivalent(BFO)". -/
def implicitMacros : List Clause :=
  [⟨obo! "treat-xrefs-as-equivalent", [.id (obo! "RO")], []⟩,
   ⟨obo! "treat-xrefs-as-equivalent", [.id (obo! "BFO")], []⟩]

/-- §5.9.1 "Every OBO-Document is automatically populated with two clauses:
idspace(RO "http://purl.obolibrary.org/obo/RO_"), idspace(BFO "http://purl.obolibrary.org/obo/BFO_")". -/
def implicitIdspaces : List Clause :=
  [⟨obo! "idspace", [.id (obo! "RO"), .str (obo! "http://purl.obolibrary.org/obo/RO_")], []⟩,
   ⟨obo! "idspace", [.id (obo! "BFO"), .str (obo! "http://purl.obolibrary.org/obo/BFO_")], []⟩]

/-- The header with the implicit clauses added. -/
def withImplicit (d : Doc) : Doc :=
  { d with header := clauseSet (d.header ++ implicitMacros ++ implicitIdspaces) }

/-- The macro tags that treat xrefs from an ID space in some way. -/
def macroTags : List Text :=
  [obo! "treat-xrefs-as-equivalent", obo! "treat-xrefs-as-is_a", obo! "treat-xrefs-as-has-subclass",
   obo! "treat-xrefs-as-genus-differentia", obo! "treat-xrefs-as-reverse-genus-differentia",
   obo! "treat-xrefs-as-relationship"]

/-- §4.4.1 "It is illegal to override these": a header that treats xrefs to RO or BFO by another
macro, or declares the RO or BFO ID space with another IRI (our reading of "override"). -/
def overridesImplicit (d : Doc) : Bool :=
  d.header.any fun c =>
    let pfx := c.vals.head?
    let isROBFO := pfx == some (.id (obo! "RO")) || pfx == some (.id (obo! "BFO"))
    isROBFO &&
      ((macroTags.contains c.tag && c.tag != obo! "treat-xrefs-as-equivalent") ||
       (c.tag == obo! "idspace" && !implicitIdspaces.contains c))

/-! ## §4.4.2 Header macro translation -/

/-- A clause added by a header macro, with the identifier and type of the frame it goes to. -/
structure Added where
  frame : Text
  kind : FrameKind
  clause : Clause
  deriving DecidableEq, Repr

/-- The xrefs of a frame whose identifier has the prefix `p`: `xref(Prefix:B) ∈ Frame[A]`. -/
def xrefsWithPrefix (f : Frame) (p : Text) : List Text :=
  (f.withTag (obo! "xref")).flatMap fun c =>
    c.vals.flatMap fun v => match v with
      | .xrefs xs => (xs.filter fun x => idPrefix? x.id == some p).map (·.id)
      | _ => []

/-- The clauses one header macro adds for one frame `A` and one xref `Prefix:B` (rows of the
table "Header Macros").  `fs` are the frames of the document (for the preconditions). -/
def macroRow (rd : Reading) (fs : List Frame) (m : Clause) (a : Frame) (x : Text) : List Added :=
  let noInter (i : Text) : Bool := match frameOf fs i with
    | some f => (f.withTag (obo! "intersection_of")).isEmpty
    | none => true
  let b := (idLocal? x).getD x
  match m.tag, m.vals with
  | t, [.id _] =>
    if t == obo! "treat-xrefs-as-equivalent" then
      [⟨a.id, a.kind, ⟨obo! "equivalent_to", [.id x], []⟩⟩]
    else if t == obo! "treat-xrefs-as-is_a" then
      [⟨a.id, a.kind, ⟨obo! "is_a", [.id x], []⟩⟩]
    else if t == obo! "treat-xrefs-as-has-subclass" then
      match rd with
      | .printed =>
        -- "is_a(Prefix:A) ∈ Frame[B]"
        let p := (idPrefix? x).getD []
        [⟨b, .term, ⟨obo! "is_a", [.id (p ++ [cColon] ++ a.id)], []⟩⟩]
      | .repaired => [⟨x, a.kind, ⟨obo! "is_a", [.id a.id], []⟩⟩]
    else []
  | t, [.id _, .id r, .id c] =>
    if t == obo! "treat-xrefs-as-genus-differentia" then
      -- precondition `intersection_of(...) ∉ Frame[A]`; adds `intersection_of(X:B)` (X read as
      -- the prefix, i.e. the xref itself) and `intersection_of(Rel-ID Class-ID)`
      if noInter a.id then
        [⟨a.id, a.kind, ⟨obo! "intersection_of", [.id x], []⟩⟩,
         ⟨a.id, a.kind, ⟨obo! "intersection_of", [.id r, .id c], []⟩⟩]
      else []
    else if t == obo! "treat-xrefs-as-reverse-genus-differentia" then
      match rd with
      | .printed =>
        -- "intersection_of(...) ∉ Frame[B]", "intersection_of(X:A) ∈ Frame[B]"
        let p := (idPrefix? x).getD []
        if noInter b then
          [⟨b, .term, ⟨obo! "intersection_of", [.id (p ++ [cColon] ++ a.id)], []⟩⟩,
           ⟨b, .term, ⟨obo! "intersection_of", [.id r, .id c], []⟩⟩]
        else []
      | .repaired =>
        if noInter x then
          [⟨x, a.kind, ⟨obo! "intersection_of", [.id a.id], []⟩⟩,
           ⟨x, a.kind, ⟨obo! "intersection_of", [.id r, .id c], []⟩⟩]
        else []
    else []
  | t, [.id _, .id r] =>
    if t == obo! "treat-xrefs-as-relationship" then
      [⟨a.id, a.kind, ⟨obo! "relationship", [.id r, .id x], []⟩⟩]
    else []
  | _, _ => []

/-- §4.4.2: all clauses added by the header macros (implicit ones included if `withImplicit` was
applied).  "Note that the original xref tags are not removed from the source ontology."  The
preconditions are evaluated on the source document (all macros apply simultaneously;
Observation 17). -/
def macroClauses (rd : Reading) (d : Doc) : List Added :=
  dedup <| (d.header.filter fun m => macroTags.contains m.tag).flatMap fun m =>
    match m.vals with
    | .id p :: _ => d.frames.flatMap fun a => (xrefsWithPrefix a p).flatMap fun x => macroRow rd d.frames m a x
    | _ => []

/-- The relations used in the header macros (the `Rel-ID` of the genus-differentia and
relationship macros). -/
def macroRelations (d : Doc) : List Text :=
  dedup <| (d.header.filter fun m => macroTags.contains m.tag).filterMap fun m =>
    match m.vals with
    | [.id _, .id r, .id _] => some r
    | [.id _, .id r] => some r
    | _ => none

/-- §4.4.2 "These clauses are expanded into a fresh ontology, which can be optionally imported.
In addition, any Typedef frames for relations used in a header macro are also copied into the
corresponding bridge ontology": the bridge document (its header is the source header, so that
identifiers translate the same way). -/
def bridgeDoc (rd : Reading) (d : Doc) : Doc :=
  let added := macroClauses rd d
  let fr : List Frame := mergeFrames (added.map fun a => ⟨a.kind, a.frame, [a.clause]⟩)
  let tds := (macroRelations d).filterMap (typedefOf d.frames)
  ⟨d.header, fr ++ tds⟩

/-! ## §4.4 Tag cardinality constraints -/

/-- Where a row of the cardinality table applies ("Frame" column). -/
inductive Scope
  | header
  | any
  | typedef
  | instance
  | termOrTypedef
  deriving DecidableEq, Repr

/-- The "Cardinality (Normative)" column. -/
inductive Card
  | zeroOrOne
  | one
  | zeroOrTwoPlus
  deriving DecidableEq, Repr

/-- §4.4 table "Cardinality Constraints", one entry per row, in the order printed.  The header
row is printed `format_version` (the tag is `format-version`; Observation 18). -/
def cardinalityTable (rd : Reading) : List (Text × Scope × Card) :=
  [(obo! "ontology", .header, .zeroOrOne),
   (match rd with | .printed => obo! "format_version" | .repaired => obo! "format-version",
     .header, .zeroOrOne),
   (obo! "date", .header, .zeroOrOne),
   (obo! "default-namespace", .header, .zeroOrOne),
   (obo! "saved-by", .header, .zeroOrOne),
   (obo! "auto-generated-by", .header, .zeroOrOne),
   (obo! "is_anonymous", .any, .zeroOrOne),
   (obo! "name", .any, .zeroOrOne),
   (obo! "namespace", .any, .one),
   (obo! "def", .any, .zeroOrOne),
   (obo! "comment", .any, .zeroOrOne),
   (obo! "domain", .typedef, .zeroOrOne),
   (obo! "range", .typedef, .zeroOrOne),
   (obo! "is_anti_symmetric", .any, .zeroOrOne),
   (obo! "is_cyclic", .any, .zeroOrOne),
   (obo! "is_reflexive", .any, .zeroOrOne),
   (obo! "is_symmetric", .any, .zeroOrOne),
   (obo! "is_transitive", .any, .zeroOrOne),
   (obo! "is_functional", .any, .zeroOrOne),
   (obo! "is_inverse_functional", .any, .zeroOrOne),
   (obo! "is_obsolete", .any, .zeroOrOne),
   (obo! "instance_of", .instance, .zeroOrOne),
   (obo! "intersection_of", .termOrTypedef, .zeroOrTwoPlus),
   (obo! "union_of", .termOrTypedef, .zeroOrTwoPlus),
   (obo! "created_by", .any, .zeroOrOne),
   (obo! "creation_date", .any, .zeroOrOne),
   (obo! "is_metadata_tag", .typedef, .zeroOrOne),
   (obo! "is_class_level", .typedef, .zeroOrOne)]

/-- Does a count satisfy a cardinality? -/
def Card.ok : Card → Nat → Bool
  | .zeroOrOne, n => n ≤ 1
  | .one, n => n == 1
  | .zeroOrTwoPlus, n => n != 1

/-- Does a frame row apply to a frame type? -/
def Scope.appliesTo : Scope → FrameKind → Bool
  | .any, _ => true
  | .typedef, k => k == .typedef
  | .instance, k => k == .instance
  | .termOrTypedef, k => k == .term || k == .typedef
  | .header, _ => false

/-- §4.4: every row holds ("These constraints must hold after frames with identical ids have been
combined"; "Any tag not mentioned has free cardinality"). -/
def cardinalityOk (rd : Reading) (d : Doc) : Bool :=
  (cardinalityTable rd).all fun (t, sc, card) =>
    if sc == .header then card.ok (d.headerWithTag t).length
    else d.frames.all fun f => !sc.appliesTo f.kind || card.ok (f.withTag t).length

/-- §4.4 "If a frame with an intersection_of clause has exactly one intersection_of(Class-ID)
clause, then the frame is said to have a genus-differentia definition". -/
def genusDifferentia (f : Frame) : Bool :=
  ((f.withTag (obo! "intersection_of")).filter fun c => c.vals.length == 1).length == 1

/-! ## The processed document and well-formedness -/

/-- Parameters of the parser's free choices (§4.3). -/
structure ProcParams where
  /-- namespace assigned "arbitrarily" when there is no default-namespace -/
  nsFallback : Text
  /-- ontology value derived from the source URL -/
  ontFallback : Text

/-- The abstract document after the processing of §4.1.1, §4.3, §4.4.1 and §5.9.1. -/
def process (pp : ProcParams) (d : Doc) : Doc :=
  withImplicit (ensureOntology pp.ontFallback (assignNamespaces pp.nsFallback
    { d with frames := mergeFrames d.frames }))

/-- The structural constraints of §4 on a processed document. -/
def structurallyValid (rd : Reading) (d : Doc) : Bool :=
  noKindConflict d && metadataTagOk d && cardinalityOk rd d && !overridesImplicit d

end Owl2Verify.SemWeb.Full.OboFormat
