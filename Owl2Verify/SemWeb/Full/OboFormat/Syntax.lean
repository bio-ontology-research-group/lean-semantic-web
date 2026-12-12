import Owl2Verify.SemWeb.Full.OboFormat.Grammar

/-!
# OBO Flat File Format 1.4: abstract syntax (§3.1) and identifier categories (§2.5)

§3.1: "Each frame has a set of clauses, or <tag,value> pairs ... In the OBO Abstract syntax a
clause is written <Tag>(<V1>...<Vn>)."  A clause here is a tag, its list of values and the
qualifiers of its trailing qualifier block (§2.3).

Identifiers are kept as their source text (escapes not resolved), because the category of an
identifier (§2.5) depends on whether its colon is escaped; strings are kept decoded.
-/

namespace Owl2Verify.SemWeb.Full.OboFormat

open Gram (LexParams defaultLex)

/-- §2.3 `Qualifier ::= Rel-ID '=' QuotedString`: the name (source text of the `Rel-ID`) and the
decoded value. -/
structure Qualifier where
  name : Text
  value : Text
  deriving DecidableEq, Repr

/-- §2.6 `Xref ::= ID [ ws QuotedString ]` and `XrefListItem`: the identifier (source text) and
the optional decoded description. -/
structure Xref where
  id : Text
  desc : Option Text
  deriving DecidableEq, Repr

/-- A clause value (§3.1 `<V1>...<Vn>`). -/
inductive Value
  /-- a `QuotedString` or `UnquotedString` (decoded), a date, a scope keyword, an IRI -/
  | str (t : Text)
  /-- an identifier (source text) -/
  | id (t : Text)
  /-- a Boolean of a `<T>-BT` clause -/
  | bool (b : Bool)
  /-- an `XrefList` -/
  | xrefs (l : List Xref)
  deriving DecidableEq, Repr

/-- A clause `<Tag>(<V1>...<Vn>)` with its trailing qualifiers. -/
structure Clause where
  tag : Text
  vals : List Value
  quals : List Qualifier := []
  deriving DecidableEq, Repr

/-- §3.1 `entity-frame ::= term-frame | typedef-frame | instance-frame`. -/
inductive FrameKind
  | term
  | typedef
  | instance
  deriving DecidableEq, Repr

/-- A frame: its type, its identifier (value of the `id` tag) and its other clauses. -/
structure Frame where
  kind : FrameKind
  id : Text
  clauses : List Clause
  deriving DecidableEq, Repr

/-- §3.1 `OBO-Doc := header-frame { entity-frame } nl*`. -/
structure Doc where
  header : List Clause
  frames : List Frame
  deriving DecidableEq, Repr

/-- The frame-opening keyword (§3.3-§3.5). -/
def FrameKind.keyword : FrameKind → Text
  | .term => obo! "[Term]"
  | .typedef => obo! "[Typedef]"
  | .instance => obo! "[Instance]"

/-! ## Accessors -/

/-- The clauses of a frame with a given tag. -/
def Frame.withTag (f : Frame) (t : Text) : List Clause := f.clauses.filter (·.tag == t)

/-- The header clauses with a given tag. -/
def Doc.headerWithTag (d : Doc) (t : Text) : List Clause := d.header.filter (·.tag == t)

/-- Does the frame contain the clause `t(true)`? -/
def Frame.hasTrue (f : Frame) (t : Text) : Bool := f.clauses.any fun c => c.tag == t && c.vals == [.bool true]

/-- The first value of a clause, as text (identifier source text or string). -/
def Clause.text1 (c : Clause) : Option Text :=
  match c.vals with
  | .str t :: _ => some t
  | .id t :: _ => some t
  | _ => none

/-- The identifiers among the values of a clause. -/
def Clause.ids (c : Clause) : List Text :=
  c.vals.filterMap fun v => match v with | .id t => some t | _ => none

/-- The value of the qualifier `n`, if present (the first one). -/
def qualVal (qs : List Qualifier) (n : Text) : Option Text :=
  (qs.find? fun q => q.name == n).map (·.value)

/-! ## §2.5 identifier categories -/

/-- The category of an identifier (§2.5 `ID ::= Prefixed-ID | Unprefixed-ID | URL-as-ID`).
Prefix and local part are decoded.  `URL-as-ID` is tested first (Observation 11). -/
inductive IdCat
  | canonical (pfx loc : Text)
  | nonCanonical (pfx loc : Text)
  | unprefixed (t : Text)
  | url (t : Text)
  deriving DecidableEq, Repr

/-- Split a list of `OBOChar`s at its first plain (unescaped) colon. -/
def splitPlainColon : List OC → Option (List OC × List OC)
  | [] => none
  | o :: os =>
    if o.isPlain cColon then some ([], os)
    else (splitPlainColon os).map fun p => (o :: p.1, p.2)

/-- Plain code points of a list of `OBOChar`s, if none is escaped. -/
def plainText? : List OC → Option Text
  | [] => some []
  | .plain c :: r => (plainText? r).map (c :: ·)
  | .esc _ :: _ => none

/-- §2.5 `Canonical-IDPrefix ::= Alpha-Char { ( '_' | Alpha-Char ) }`. -/
def isCanonicalPrefix (t : Text) : Bool :=
  match t with
  | [] => false
  | c :: r => isAlphaChar c && r.all fun d => d == cUnderscore || isAlphaChar d

/-- Classify an identifier given by its source text. -/
def classifyId (raw : Text) : IdCat :=
  let ocs := (lexOCs raw).1
  if isPrefix (obo! "http:") raw || isPrefix (obo! "https:") raw then .url (ocsDecode ocs)
  else match splitPlainColon ocs with
    | none => .unprefixed (ocsDecode ocs)
    | some (p, l) =>
      match plainText? p, plainText? l with
      | some pt, some lt =>
        if isCanonicalPrefix pt && lt.all isDigit then .canonical pt lt
        else .nonCanonical (ocsDecode p) (ocsDecode l)
      | _, _ => .nonCanonical (ocsDecode p) (ocsDecode l)

/-- The `Any-IDPrefix` of an identifier, if it is prefixed (decoded). -/
def idPrefix? (raw : Text) : Option Text :=
  match classifyId raw with
  | .canonical p _ => some p
  | .nonCanonical p _ => some p
  | _ => none

/-- The local part of a prefixed identifier (decoded). -/
def idLocal? (raw : Text) : Option Text :=
  match classifyId raw with
  | .canonical _ l => some l
  | .nonCanonical _ l => some l
  | _ => none

/-- The classifier agrees with the grammar on the §2.5 examples used in the guide and the
specification. -/
example :
    classifyId (obo! "GO:0005634") = .canonical (obo! "GO") (obo! "0005634") ∧
    classifyId (obo! "NCBITaxon:7955") = .canonical (obo! "NCBITaxon") (obo! "7955") ∧
    classifyId (obo! "ZFIN:ZDB-ANAT-010921-563") = .nonCanonical (obo! "ZFIN") (obo! "ZDB-ANAT-010921-563") ∧
    classifyId (obo! "part_of") = .unprefixed (obo! "part_of") ∧
    classifyId (obo! "a\\:b") = .unprefixed (obo! "a:b") ∧
    classifyId (obo! "http://x.org/a") = .url (obo! "http://x.org/a") := by decide +kernel

/-! ## Clause shapes and tag tables (§3.2-§3.5, repaired reading) -/

/-- The value syntax of a tag, as used by the deterministic parser. -/
inductive Shape
  /-- `<T>-TVP`: `UnquotedString` up to the trailing qualifiers / comment -/
  | tvp
  /-- `<T>-BT` -/
  | bt
  /-- one identifier -/
  | id
  /-- `Class-ID | Relation-ID ws Class-ID` (Term `intersection_of`) -/
  | idOrIdId
  /-- two identifiers -/
  | idId
  /-- `QuotedString ws XrefList` -/
  | strXrefs
  /-- `QuotedString ws SynonymScope [ ws SynonymType-ID ] ws XrefList` -/
  | synonym
  /-- `Xref` -/
  | xref
  /-- `Relation-ID ws ( QuotedString ws XSD-Type | ID )` -/
  | propVal
  /-- `ISO-8601-DateTime` -/
  | isoDate
  deriving DecidableEq, Repr

/-- §3.3 term-frame-clause tags with their shapes. -/
def termTags : List (Text × Shape) :=
  [(obo! "is_anonymous", .bt), (obo! "name", .tvp), (obo! "namespace", .id), (obo! "alt_id", .id),
   (obo! "def", .strXrefs), (obo! "comment", .tvp), (obo! "subset", .id), (obo! "synonym", .synonym),
   (obo! "xref", .xref), (obo! "builtin", .bt), (obo! "property_value", .propVal), (obo! "is_a", .id),
   (obo! "intersection_of", .idOrIdId), (obo! "union_of", .id), (obo! "equivalent_to", .id),
   (obo! "disjoint_from", .id), (obo! "relationship", .idId), (obo! "is_obsolete", .bt),
   (obo! "replaced_by", .id), (obo! "consider", .id), (obo! "created_by", .tvp),
   (obo! "creation_date", .isoDate)]

/-- §3.4 typedef-frame-clause tags with their shapes (repaired: `is_obsolete`). -/
def typedefTags : List (Text × Shape) :=
  [(obo! "is_anonymous", .bt), (obo! "name", .tvp), (obo! "namespace", .id), (obo! "alt_id", .id),
   (obo! "def", .strXrefs), (obo! "comment", .tvp), (obo! "subset", .id), (obo! "synonym", .synonym),
   (obo! "xref", .xref), (obo! "property_value", .propVal), (obo! "domain", .id), (obo! "range", .id),
   (obo! "builtin", .bt), (obo! "holds_over_chain", .idId), (obo! "is_anti_symmetric", .bt),
   (obo! "is_cyclic", .bt), (obo! "is_reflexive", .bt), (obo! "is_symmetric", .bt),
   (obo! "is_transitive", .bt), (obo! "is_functional", .bt), (obo! "is_inverse_functional", .bt),
   (obo! "is_a", .id), (obo! "intersection_of", .id), (obo! "union_of", .id),
   (obo! "equivalent_to", .id), (obo! "disjoint_from", .id), (obo! "inverse_of", .id),
   (obo! "transitive_over", .id), (obo! "equivalent_to_chain", .idId), (obo! "disjoint_over", .id),
   (obo! "relationship", .idId), (obo! "is_obsolete", .bt), (obo! "replaced_by", .id),
   (obo! "consider", .id), (obo! "created_by", .tvp), (obo! "creation_date", .isoDate),
   (obo! "expand_assertion_to", .strXrefs), (obo! "expand_expression_to", .strXrefs),
   (obo! "is_metadata_tag", .bt), (obo! "is_class_level", .bt)]

/-- §3.5 instance-frame-clause tags with their shapes (repaired: `is_obsolete`, and
`property_value` in the Term form, which includes `Relation-ID ws ID`). -/
def instanceTags : List (Text × Shape) :=
  [(obo! "is_anonymous", .bt), (obo! "name", .tvp), (obo! "namespace", .id), (obo! "alt_id", .id),
   (obo! "def", .strXrefs), (obo! "comment", .tvp), (obo! "subset", .id), (obo! "synonym", .synonym),
   (obo! "xref", .xref), (obo! "property_value", .propVal), (obo! "instance_of", .id),
   (obo! "relationship", .idId), (obo! "created_by", .tvp), (obo! "creation_date", .isoDate),
   (obo! "is_obsolete", .bt), (obo! "replaced_by", .id), (obo! "consider", .id)]

/-- The tag table of a frame type. -/
def FrameKind.tags : FrameKind → List (Text × Shape)
  | .term => termTags
  | .typedef => typedefTags
  | .instance => instanceTags

end Owl2Verify.SemWeb.Full.OboFormat
