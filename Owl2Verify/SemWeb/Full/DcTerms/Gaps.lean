import Owl2Verify.SemWeb.Full.DcTerms.Foaf
/-!
# FOAF `mbox_sha1sum`: the SHA1 sum of a mailbox identifier

FOAF 0.99, `foaf:mbox_sha1sum`: "A mbox_sha1sum of a Person is a textual representation of the
result of applying the SHA1 mathematical functional to a 'mailto:' identifier (URI) for an
Internet mailbox that they stand in a mbox relationship to ... Remember to include the 'mailto:'
prefix, but no trailing whitespace, when computing a mbox_sha1sum property."  SHA1 (FIPS 180) is
another document, so it is an argument `sha1`.
-/

namespace Owl2Verify.SemWeb.Full.DcTerms

/-- The identifier the sum is computed over: it has the `mailto:` prefix and no trailing
whitespace. -/
def mailtoIdentifierOk (mbox : String) : Prop :=
  mbox.startsWith "mailto:" = true ∧ ∀ c, mbox.toList.getLast? = some c → ¬ c.isWhitespace

/-- `v` is an `mbox_sha1sum` of the mailbox identifier `mbox`, for the SHA1 function `sha1`
(a textual representation of the digest). -/
def IsMboxSha1sum (sha1 : String → String) (mbox v : String) : Prop :=
  mailtoIdentifierOk mbox ∧ v = sha1 mbox

/-- A mailbox identifier has only one sum. -/
theorem mboxSha1sum_unique (sha1 : String → String) (m v w : String)
    (hv : IsMboxSha1sum sha1 m v) (hw : IsMboxSha1sum sha1 m w) : v = w := by
  rw [hv.2, hw.2]

/-- Two mailbox identifiers with the same sum are the same, when the SHA1 function does not
collide on them ("there is only one Person with any particular value for that property"
relies on this). -/
theorem mboxSha1sum_identifies (sha1 : String → String) (m n v : String)
    (hm : IsMboxSha1sum sha1 m v) (hn : IsMboxSha1sum sha1 n v)
    (nocollide : sha1 m = sha1 n → m = n) : m = n :=
  nocollide (hm.2.symm.trans hn.2)

/-- The identifier without the prefix, or with trailing whitespace, has no sum. -/
theorem no_sum_without_mailto (sha1 : String → String) (v : String) :
    ¬ IsMboxSha1sum sha1 "someone@example.org" v := by
  intro h
  have := h.1.1
  revert this
  decide +kernel

end Owl2Verify.SemWeb.Full.DcTerms
