import Owl2Verify.SemWeb.Full.SchemaOrg.Vocab

/-!
  Owl2Verify.SemWeb.Full.SchemaOrg.Extension
  The extension mechanism (https://schema.org/docs/extension.html, linked from the data model's
  Conformance section), the sections described on the Schemas page
  (https://schema.org/docs/schemas.html) and the meta-section page, and the http/https rule of
  the developers page.  Mostly process text; what has formal content is a classification of
  terms into sections, the advice attached to each section, and the life cycle of a pending
  term.
-/

namespace Owl2Verify.SemWeb.Full.SchemaOrg
namespace Ext

/-- Sections (the `schema:isPartOf` labels).  Extension page: "Terms from these hosted extensions
    are now considered fully part of schema.org, although they remain tagged with a label
    corresponding to the extension it originated from."  Schemas page: sections auto, bib,
    health-lifesci, meta, pending; and the Attic.  `core` is the absence of a label. -/
inductive Sec where
  | core | auto | bib | healthLifesci | «meta» | pending | attic
  deriving DecidableEq, Repr

/-- Advice to publishers. -/
inductive Advice where
  /-- ordinary use -/
  | use
  /-- "Implementors and publishers are cautioned that terms in the pending section may lack
      consensus and that terminology and definitions could still change significantly" -/
  | caution
  /-- meta: "These terms are not intended for general usage in the public Web." -/
  | notForPublicWeb
  /-- attic: "Implementors and data publishers are cautioned not to use terms in the attic
      area." -/
  | doNotUse
  deriving DecidableEq, Repr

def advice : Sec → Advice
  | .core | .auto | .bib | .healthLifesci => .use
  | .pending => .caution
  | .«meta» => .notForPublicWeb
  | .attic => .doNotUse

/-- Is a term of this section part of schema.org?  Hosted sections are "fully part of
    schema.org" ("from the perspective of a publisher, these are simply schema.org
    properties"); pending terms are in schema.org "on an experimental basis"; attic terms are
    "archived" (choice: not part of the current vocabulary; the developers page's
    schemaorg-current file excludes them, schemaorg-all includes them). -/
def isCurrent : Sec → Bool
  | .attic => false
  | _ => true

/-- Schemas page: "Unlike other core and section terms, these areas [pending, attic] may be
    updated at any time without the need for a full release." -/
def updatableWithoutRelease : Sec → Bool
  | .pending | .attic => true
  | _ => false

/-- Events in the life of a term. -/
inductive Event where
  /-- Extension page: "a term will be incorporated into the core" -/
  | incorporate
  /-- "or get dropped" (Schemas page: "removed from pending as not accepted into the full
      vocabulary" go to the attic) -/
  | drop
  /-- Schemas page: terms "deprecated from the core and other sections" go to the attic -/
  | deprecate
  /-- Extension page: hosted-section labels "may be dropped or simplified" -/
  | dropLabel
  deriving DecidableEq, Repr

/-- The life cycle.  Choice: events that the text does not describe for a section leave the
    term where it is. -/
def step : Sec → Event → Sec
  | .pending, .incorporate => .core
  | .pending, .drop => .attic
  | .attic, _ => .attic
  | _, .deprecate => .attic
  | .auto, .dropLabel | .bib, .dropLabel | .healthLifesci, .dropLabel => .core
  | sec, _ => sec

/-- "After a period of time of being in a pending status ... a term will be incorporated into
    the core or get dropped": the two decisions on a pending term lead out of pending. -/
theorem pending_decisions :
    step .pending .incorporate = .core ∧ step .pending .drop = .attic := ⟨rfl, rfl⟩

/-- Nothing leaves the attic in this model (the text describes no way back). -/
theorem attic_final (es : List Event) : es.foldl step .attic = .attic := by
  induction es with
  | nil => rfl
  | cons e es ih => simpa [List.foldl, step] using ih

/-- Dropping a hosted label keeps the term current ("these labels may be dropped or
    simplified"). -/
theorem dropLabel_keeps_current (sec : Sec) (h : isCurrent sec = true) :
    isCurrent (step sec .dropLabel) = true := by
  cases sec <;> simp_all [step, isCurrent]

/-- The section of a fragment term, from its `schema:isPartOf` statement (the fragment has only
    meta and pending labels). -/
def sectionOf (x : Term) : Sec :=
  match (fragmentTriples.filter (fun t => t.1 == x && t.2.1 == .isPartOf)).head? with
  | some (_, _, .sec_meta) => .«meta»
  | some (_, _, .sec_pending) => .pending
  | _ => .core

/-- Meta-section page: "6 Terms defined in the 'meta' section. Types (2) Class, Property.
    Properties (4) domainIncludes, inverseOf, rangeIncludes, supersededBy." -/
theorem meta_section :
    Term.all.filter (fun x => sectionOf x == .«meta») =
      [.Class, .Property, .domainIncludes, .rangeIncludes, .inverseOf, .supersededBy] := by
  decide +kernel

/-- CssSelectorType and XPathType are pending terms (term pages); the core data types are not
    in any section. -/
theorem pending_datatypes :
    sectionOf .CssSelectorType = .pending ∧ sectionOf .XPathType = .pending ∧
    ([Term.Text, .URL, .Number, .Boolean, .Date, .DateTime, .Time].all
      (fun x => sectionOf x == .core)) = true := by
  decide +kernel

/-! ## http and https

  Developers page: "the Schema.org URI is sometimes written with 'http', and sometimes with
  'https'. Consuming applications are encouraged to accept both representations". -/

def httpPrefix : List Char := "http://schema.org/".toList
def httpsPrefix : List Char := "https://schema.org/".toList

/-- Drop a prefix if present. -/
def stripPrefix : List Char → List Char → Option (List Char)
  | [], s => some s
  | _ :: _, [] => none
  | c :: cs, d :: ds => if c = d then stripPrefix cs ds else none

/-- The `https` form of a schema.org IRI (other IRIs unchanged). -/
def canonical (iri : List Char) : List Char :=
  match stripPrefix httpPrefix iri with
  | some rest => httpsPrefix ++ rest
  | none => iri

/-- A consumer that accepts both representations: two IRIs name the same term when their
    canonical forms agree. -/
def sameTerm (a b : List Char) : Bool := canonical a == canonical b

theorem stripPrefix_append (p r : List Char) : stripPrefix p (p ++ r) = some r := by
  induction p with
  | nil => rfl
  | cons c cs ih => simp [stripPrefix, ih]

/-- An `https` schema.org IRI does not start with `http://schema.org/`. -/
theorem stripPrefix_https (r : List Char) : stripPrefix httpPrefix (httpsPrefix ++ r) = none := by
  simp [httpPrefix, httpsPrefix, stripPrefix]

/-- Canonicalisation is idempotent. -/
theorem canonical_idem (iri : List Char) : canonical (canonical iri) = canonical iri := by
  unfold canonical
  cases h : stripPrefix httpPrefix iri with
  | some rest => simp [stripPrefix_https]
  | none => simp [h]

example : sameTerm "http://schema.org/Person".toList "https://schema.org/Person".toList = true := by
  decide
example : sameTerm "http://example.org/Person".toList "https://example.org/Person".toList = false := by
  decide

/-- External extensions: "where a third party might want to host a broadly applicable extension
    themselves (e.g., http://gs1.org/voc) will continue as before"; "The schema.org steering
    group does not officially approve external extensions - they are fully independent."  An
    IRI is external when it is not a schema.org IRI in either form. -/
def isExternal (iri : List Char) : Bool := (stripPrefix httpsPrefix (canonical iri)).isNone

example : isExternal "http://gs1.org/voc/Product".toList = true := by decide
example : isExternal "http://schema.org/Product".toList = false := by decide

end Ext
end Owl2Verify.SemWeb.Full.SchemaOrg
