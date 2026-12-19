import LeanSemanticWeb.Specs.Ldn.WebSubCore

/-!
  LeanSemanticWeb.Specs.Ldn.DefectProofs

  Statements of audited defects of the WebSub text. The module `WebSubCore` does not transcribe
  the section structure of the document, so this file adds it (own transcription).
-/

namespace LeanSemanticWeb.Specs.Ldn.DefectProofs

/-- WebSub, table of contents (saved `websub.txt`, lines 128-157): section number and title.
Own transcription, needed only to resolve cross-references. -/
def toc : List (String × String) :=
  [("1", "Definitions"), ("2", "High-level protocol flow"), ("3", "Conformance"),
   ("3.1", "Conformance"), ("3.1.1", "Conformance Classes"), ("3.1.1.1", "Publishers"),
   ("3.1.1.2", "Subscribers"), ("3.1.1.3", "Hubs"),
   ("3.2", "Candidate Recommendation Exit Criteria"), ("3.2.1", "Publisher"),
   ("3.2.2", "Subscriber"), ("3.2.3", "Hub"), ("3.2.4", "Independent"),
   ("3.2.5", "Interoperable"), ("3.2.6", "Feature"),
   ("4", "Discovery"), ("4.1", "Content Negotiation"),
   ("5", "Subscribing and Unsubscribing"), ("5.1", "Subscriber Sends Subscription Request"),
   ("5.1.1", "Subscription Parameter Details"), ("5.1.2", "Subscription Response Details"),
   ("5.2", "Subscription Validation"), ("5.3", "Hub Verifies Intent of the Subscriber"),
   ("5.3.1", "Verification Details"),
   ("6", "Publishing"), ("6.1", "Subscription Migration"),
   ("7", "Content Distribution"), ("7.1", "Authenticated Content Distribution"),
   ("7.1.1", "Recognized algorithm names"), ("7.1.2", "Signature validation"),
   ("8", "Security Considerations"), ("8.1", "Discovery"), ("8.2", "Subscriptions"),
   ("8.3", "Distribution"), ("8.4", "Security and Privacy Review")]

/-- The title of a section number, if the document has such a section. -/
def title? (n : String) : Option String := (toc.find? (fun p => p.1 == n)).map (·.2)

/-- LDN-O13, WebSub 5.1, 5.1.1, 7: the section references are not those of this document's
numbering. 5.1 sends verification to "Section 4.3", which does not exist (Section 4 has only
4.1), while 5.1.2 itself, correctly, points to Section 5.3 for verification; 5.1.1 and 7 send
discovery to "Section 3", which is "Conformance", whereas discovery is Section 4. Depends on
the table of contents `toc` transcribed above. -/
theorem ldn_o13_section_references :
    title? "4.3" = none ∧
    title? "3" = some "Conformance" ∧
    title? "5.3" = some "Hub Verifies Intent of the Subscriber" ∧
    title? "4" = some "Discovery" := by
  decide +kernel

end LeanSemanticWeb.Specs.Ldn.DefectProofs
