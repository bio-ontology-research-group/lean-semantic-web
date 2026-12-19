import LeanSemanticWeb.Specs.SolidWac

/-!
  Defect statements for the Solid WAC module (batch d14).
-/

namespace LeanSemanticWeb.Specs.SolidWac.DefectProofs
open LeanSemanticWeb.Specs.SolidWac

/-- Reading of `acl:agentGroup` by the ontology comment of `acl:agentGroup` ("any entity which is
    a vcard:member of the group"): the group document has the triple `grp vcard:member w`.
    Own helper; the module's `groupMember` is the reading of WAC 4.3 (`vcard:hasMember`). -/
def groupMemberOntology (env : Env) (grp w : String) : Bool :=
  decide (⟨.iri grp, .iri V.vcardMember, .iri w⟩ ∈ env.groupDoc grp)

/-- A group document with a single `vcard:hasMember` triple.  Own helper. -/
def envHasMember : Env :=
  ⟨fun g => if g = "https://g.example/grp" then
      [⟨.iri g, .iri V.vcardHasMember, .iri "https://bob.example/#me"⟩] else [], fun _ => false⟩

/-- SOLID-WAC-O1, WAC 4.3 against the `acl:agentGroup` comment of acl.ttl: the two readings of
    group membership (`vcard:hasMember` in the text, `vcard:member` in the ontology comment)
    differ on a group document that uses one predicate only: Bob is a member under the text
    and not under the ontology comment. -/
theorem solid_wac_o1_group_membership_predicate :
    groupMember envHasMember "https://g.example/grp" "https://bob.example/#me" = true ∧
    groupMemberOntology envHasMember "https://g.example/grp" "https://bob.example/#me" = false := by
  decide +kernel

/-- The namespace of `stat` as the Prefixes and Namespaces table of the Solid Protocol prints
    it: `http://www.w3.org/ns/posix/stat`, no `#`.  Own transcription of the table cell. -/
def statNsTable : String := "http://www.w3.org/ns/posix/stat"

/-- SOLID-WAC-O13, Solid Protocol 1.2 table: expanding `stat:size` by plain concatenation with the
    table's namespace gives `…/posix/statsize`, not the term of the POSIX vocabulary
    (`…/posix/stat#size`, the module's `statNs`). -/
theorem solid_wac_o13_stat_namespace_without_hash :
    statNsTable ≠ statNs ∧ statNsTable ++ "size" ≠ statNs ++ "size" ∧
    statNsTable ++ "size" = "http://www.w3.org/ns/posix/statsize" := by
  decide +kernel

end LeanSemanticWeb.Specs.SolidWac.DefectProofs
