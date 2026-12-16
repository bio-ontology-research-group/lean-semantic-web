import Owl2Verify.SemWeb.Full.JsonLdExpand.Json
/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.Warnings

  The conditions under which the API says "processors SHOULD issue a warning".  The API defines
  no channel for warnings (the only observable outcome is a `JsonLdError`), so each condition is
  stated as a function from the value to the warnings a processor issues; the algorithms of
  `Context` and `Expansion` do not change the value in any of these cases (the API: "MUST NOT
  attempt to correct malformed IRIs or language tags").  BCP47 well-formedness is the parameter
  `Env.isWellFormedLanguageTag`; IRI well-formedness is `Env.isIRI`.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand

/-- The warnings of the API. -/
inductive Warning where
  /-- "not well-formed according to section 2.2.9 of [BCP47]" (§4.1.2 step 5.9.3,
  §4.2.2 step 22.1, §5.1.2 steps 13.4.8.2 and the language map step). -/
  | languageTagNotWellFormed (tag : String)
  /-- "has the form of a keyword ... SHOULD generate a warning" (§4.2.2 steps 5, 14.2.3, 15.2.2,
  §5.2.2 step 2). -/
  | keywordForm (s : String)
  /-- §3: "SHOULD issue validation warnings" for a malformed IRI. -/
  | iriNotWellFormed (s : String)
  deriving DecidableEq, Repr

/-- §4.1.2 step 5.9.3 (default language), §4.2.2 step 22.1 (`@language` of a term), §5.1.2 step
13.4.8.2 (`@language` value), and the language map step: "If value is not well-formed according
to section 2.2.9 of [BCP47], processors SHOULD issue a warning." -/
def languageWarnings (env : Env) (tag : String) : List Warning :=
  if env.isWellFormedLanguageTag tag then [] else [.languageTagNotWellFormed tag]

/-- §4.2.2 step 5: "term MUST NOT be a keyword ... If term has the form of a keyword (i.e., it
matches the ABNF rule "@"1*ALPHA), return; processors SHOULD generate a warning."  A keyword
itself raises the keyword redefinition error instead. -/
def termKeywordFormWarnings (term : String) : List Warning :=
  if !isKeyword term && hasKeywordForm term then [.keywordForm term] else []

/-- §5.2.2 step 2: "If value has the form of a keyword ..., a processor SHOULD generate a warning
and return null" (a keyword itself is returned as is by step 1). -/
def expandIriKeywordFormWarnings (value : String) : List Warning :=
  if !isKeyword value && hasKeywordForm value then [.keywordForm value] else []

/-- §3: "SHOULD issue validation warnings" for a malformed IRI (the IRI is not corrected). -/
def iriWarnings (env : Env) (s : String) : List Warning :=
  if env.isIRI s then [] else [.iriNotWellFormed s]

example (env : Env) (h : env.isWellFormedLanguageTag "en" = true) :
    languageWarnings env "en" = [] := by simp [languageWarnings, h]

example (env : Env) (h : env.isWellFormedLanguageTag "e n" = false) :
    languageWarnings env "e n" = [.languageTagNotWellFormed "e n"] := by simp [languageWarnings, h]

example : expandIriKeywordFormWarnings "@ignoreMe" = [.keywordForm "@ignoreMe"] := by decide
example : expandIriKeywordFormWarnings "@id" = [] := by decide
example : expandIriKeywordFormWarnings "@" = [] := by decide
example : termKeywordFormWarnings "@ignoreMe" = [.keywordForm "@ignoreMe"] := by decide
example : termKeywordFormWarnings "@type" = [] := by decide

end Owl2Verify.SemWeb.Full.JsonLdExpand
