import Owl2Verify.SemWeb.Full.WotTd.Constraints
/-!
  Owl2Verify.SemWeb.Full.WotTd.Compat

  WoT Thing Description 1.1: clauses whose formal content depends on knowledge outside the TD
  (TD 1.0 conformance, which security mechanisms can be combined, where a protocol accepts a
  query parameter, text direction detection, the history of a Thing Model), each stated with
  that knowledge as a parameter.
-/

namespace Owl2Verify.SemWeb.Full.WotTd

/-- 5.3.1.1 "TD 1.1 consumers MUST accept TDs satisfying the W3C WoT Thing Description 1.0
specification" (TD 1.0 conformance is a parameter; that specification is not translated). -/
def AcceptsTd10 (td10Conforms : Json → Prop) (accepts : Json → Bool) : Prop :=
  ∀ td, td10Conforms td → accepts td = true

/-- 5.3.3.4 "Only security scheme definitions which can be used together can be combined with
allOf" (which mechanisms can be used together is a parameter). -/
def allOfCompatible (compatible : Json → Json → Bool) (td : Json) : Bool :=
  (secDefs td).all (fun d =>
    let parts := (d.2.strsAt "allOf").filterMap (fun nm => ((secDefs td).find? (·.1 == nm)).map (·.2))
    parts.all (fun x => parts.all (fun y => Json.beq x y || compatible x y)))

/-- 5.3.3.1 uri: "The value uri SHOULD be specified for the name in in a security scheme only if
query is not applicable" (whether a query parameter is applicable for a scheme is a parameter). -/
def uriOnlyIfNoQuery (queryApplicable : String → Bool) (td : Json) : Bool :=
  (securityUriVars td).all (fun p => !queryApplicable p.1)

/-- 6.3.2 "When metadata such as @direction is not present, TD Consumers SHOULD use first-strong
detection as a fallback" (the first-strong rule of Unicode bidi is a parameter). -/
def UsesFirstStrong {D : Type} (dir : Json → String → D) (firstStrong : String → D) : Prop :=
  ∀ td s, (match td.get? "@context" with
    | some (.arr xs) => xs.all (fun x => !x.has "@direction")
    | _ => true) = true → dir td s = firstStrong s

/-- 9.3.1 "When the Thing Model definitions change over time, this SHOULD be reflected in the
version container": two versions of a Thing Model that differ outside `version` carry different
`version.model` values. -/
def versionReflectsChange (old new : Json) : Bool :=
  Json.beq (old.erase "version") (new.erase "version") ||
  ((old.get? "version").bind (·.strAt? "model")) != ((new.get? "version").bind (·.strAt? "model"))

/-- 9.3.1 on Example-style models: an unchanged model needs no new version; a changed model with
the same `model` string does not reflect the change. -/
example : versionReflectsChange (.obj [("title", .str "A"), ("version", .obj [("model", .str "1.0.0")])])
    (.obj [("title", .str "B"), ("version", .obj [("model", .str "1.0.0")])]) = false := by decide +kernel

/-- An allOf of two different OAuth 2.0 flows is incompatible when the parameter says so
(5.3.3.4 "it is not possible in general to combine different OAuth 2.0 flows together using allOf
unless one applies to a proxy and one to the endpoint"). -/
example : allOfCompatible (fun x y => x.strAt? "scheme" != some "oauth2" || y.strAt? "scheme" != some "oauth2" ||
      x.has "proxy" != y.has "proxy")
    (.obj [("securityDefinitions", .obj [
      ("a", .obj [("scheme", .str "oauth2"), ("flow", .str "code")]),
      ("b", .obj [("scheme", .str "oauth2"), ("flow", .str "client")]),
      ("c", .obj [("scheme", .str "combo"), ("allOf", .arr [.str "a", .str "b"])])])]) = false := by decide +kernel

end Owl2Verify.SemWeb.Full.WotTd
