import LeanSemanticWeb.Specs.JsonLdExtras.CborChecks
import LeanSemanticWeb.Specs.JsonLdExtras.YamlLdChecks
/-!
  LeanSemanticWeb.Specs.JsonLdExtras.DefectProofs

  Lean statements of audit defects in CBOR-LD 1.0 and YAML-LD 1.0 over the existing translation.
-/

namespace LeanSemanticWeb.Specs.JsonLdExtras.DefectProofs

open LeanSemanticWeb.Specs.JsonLdExtras
open LeanSemanticWeb.Specs.JsonLdExtras.Cbor

/-- An environment whose document loader serves one context document for `https://i/`. -/
def env : Env where
  fetch u := if u = "https://i/" then
      some (.map [(.str "@context", .map [(.str "a", .str "x:a")])]) else none
  isUrl := fun _ => true
  tz := 0
  rd := fun _ => 0
  registry := [⟨100, "test", .tables [("context", [("https://i/", 32768)])], none, true⟩]
  callerTable := []
  userEncode := fun _ _ => none
  userDecode := fun _ _ => none

def st0 : St := initConversion (emptyState .compression 100)

/-- JSONLD-EXTRAS-O16, CBOR-LD §7.4.1/§7.4.3: `@import` is handled in step 1 but is missing from
`keywordsMap`, so for the context `{"@import": "https://i/"}` step 6 also turns the key
`"@import"` itself into a term with definition `{"@id": "https://i/"}` and gives it a term id,
next to the imported term `a`. -/
theorem jsonldextras_o16_import_becomes_term :
    (match addContext env 4 st0 [("@import", .str "https://i/")] none with
     | .ok (st, e) =>
        decide ((e.termMap.lookup "@import").bind (fun d => tdIdStr d) = some "https://i/") &&
        (st.termToId.lookup "@import").isSome && (e.termMap.lookup "a").isSome
     | .error _ => false) = true ∧
    (keywordsMap.lookup "@import").isNone = true := by
  decide +kernel

/-- Literal reading of §7.2.5.1: step 3 returns a result map with `state` and `activeContext`
only; the `output` entry that step 10 sets is not set on this path. -/
def convertContextsCompressionLit (E : Env) (st : St) (ac : ACtx) (input output : List (IR × IR)) :
    Except CErr (St × ACtx × Option (List (IR × IR))) := do
  let (st, ac) ← applyEmbedded E st ac input
  match IR.lookup input (.str "@context") with
  | none => return (st, ac, none)
  | some _ =>
    let (st, ac, o) ← convertContextsCompression E st ac input output
    return (st, ac, some o)

/-- JSONLD-EXTRAS-O17, CBOR-LD §7.2.5.1 step 3 with §7.2.3 step 1.2: for an input without
`@context` the result of Convert Contexts for Compression carries no `output`, yet §7.2.3 step
1.2 sets `output` to `contextConversionResult.output`, which is therefore undefined (here
`none`) even though `output` was the map being built. -/
theorem jsonldextras_o17_output_undefined :
    (match convertContextsCompressionLit env st0 st0.initialActiveContext
        [(.str "name", .str "Alice")] [(.str "k", .str "v")] with
     | .ok (_, _, o) => o.isNone
     | .error _ => false) = true := by
  decide +kernel

/-- A term `p` whose definition has the scoped context `{"b": "x:b"}`. -/
def acP : ACtx :=
  .mk [("p", [("@id", .str "x:p"), ("@context", .map [(.str "b", .str "x:b")]),
              ("protected", .bool false)])] ["@type"] none

/-- JSONLD-EXTRAS-O17, CBOR-LD §7.2.3 step 8.2 vs §7.3.3: Apply Property Scoped Contexts returns
the updated `state` (here the new term `b` gets the id 100 in `termToId`), but §7.2.3 step 8.2
passes it no `state` and uses the result as the active context, so the state it returns is not
the one the conversion continues with: the state before the call has no id for `b`. -/
theorem jsonldextras_o17_property_scoped_state :
    (st0.termToId.lookup "b").isNone = true ∧
    (match applyPropertyScoped env st0 acP "p" with
     | .ok (st, _) => decide (st.termToId.lookup "b" = some 100)
     | .error _ => false) = true := by
  decide +kernel

/-- A term map with one definition. -/
def tmA : List (String × TermDef) := [("a", [("@id", .str "x:a"), ("protected", .bool false)])]

/-- JSONLD-EXTRAS-O18, CBOR-LD §7.3.2 step 1 with §7.3.5: Apply Embedded Contexts passes "the
value of '@context' in input" to Update Term Map without a guard.  For an input with no
`@context` that value is undefined and the text gives no result; the two natural completions
differ on a concrete input: absent read as an empty context `{}` empties the term map, absent
read as an empty list of contexts leaves it unchanged. -/
theorem jsonldextras_o18_absent_context_readings :
    (match updateTermMap env st0 tmA (.map []) false false with
     | .ok (_, tm) => tm.isEmpty
     | .error _ => false) = true ∧
    (match updateTermMap env st0 tmA (.arr []) false false with
     | .ok (_, tm) => tm.length = 1
     | .error _ => false) = true := by
  decide +kernel

/-- The type table of the registry entry 100 of `env`, and a different caller table. -/
def otherTable : List (String × List (String × Nat)) := [("context", [("https://i/", 5)])]

def docI : Json := .obj [("@context", .str "https://i/"), ("a", .str "v")]

/-- JSONLD-EXTRAS-O21, CBOR-LD §7.1.1 vs §7.1.2: the encoder takes `typeTable` as an input,
the decoder takes the table from the registry entry, and nothing makes them equal.  Encoding
with a table that differs from entry 100's succeeds, and decoding the result against the
registry fails with `ERR_UNDEFINED_COMPRESSED_CONTEXT`; with entry 100's own table the document
round-trips. -/
theorem jsonldextras_o21_encoder_table_not_registry :
    (match encodeCborLd env otherTable 100 docI with
     | .ok bs => (match decodeCborLd env bs with
         | .error .ERR_UNDEFINED_COMPRESSED_CONTEXT => true
         | _ => false)
     | .error _ => false) = true ∧
    (match encodeCborLd env [("context", [("https://i/", 32768)])] 100 docI with
     | .ok bs => (match decodeCborLd env bs with
         | .ok j => Json.beq j docI
         | .error _ => false)
     | .error _ => false) = true := by
  decide +kernel

/-! ## YAML-LD test manifest -/

/-- An entry of the YAML-LD test manifest (`yaml-ld-manifest.jsonld`): the evaluation type and
`req` of the test, and its `option` flags. -/
structure ManifestEntry where
  id : String
  positive : Bool
  req : String
  extendedYAML : Bool
  normative : Bool

/-- The manifest entry `#cir-scalar-other-1-positive`, name "Scalars with other node tags
(ignored without extendedYAML)", transcribed. -/
def cirScalarOther1 : ManifestEntry :=
  ⟨"#cir-scalar-other-1-positive", true, "must", true, false⟩

/-- The manifest entry `#cir-scalar-i18n-1-positive`, name "language-tagged string with
internationalization (ignored without extendedYAML)", transcribed. -/
def cirScalarI18n1 : ManifestEntry :=
  ⟨"#cir-scalar-i18n-1-positive", true, "must", true, false⟩

open LeanSemanticWeb.Specs.JsonLdExtras.YamlLd in
/-- JSONLD-EXTRAS-O2, YAML-LD §4.3.1 vs the test manifest: both entries are positive tests with
`req` "must", but the loader of the specification (basic profile, §4.3.1: a scalar whose tag is
outside the Core Schema is an error) rejects their inputs with `loading document failed`;
the entries pass only with the `extendedYAML` option, which is not part of the normative
algorithm. -/
theorem jsonldextras_o2_positive_tests_fail_basic :
    cirScalarOther1.positive = true ∧ cirScalarOther1.req = "must" ∧
    cirScalarI18n1.positive = true ∧ cirScalarI18n1.req = "must" ∧
    Checks.bothErr Checks.other1 .loadingDocumentFailed = true ∧
    Checks.errIs (loadDoc basicBuilder
      (Checks.sq [Checks.p "Plain String",
        .scalar none (some (i18nNs ++ "en-US")) true "String in US English"]))
      .loadingDocumentFailed = true := by
  decide +kernel

end LeanSemanticWeb.Specs.JsonLdExtras.DefectProofs
