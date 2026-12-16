/-!
  Owl2Verify.SemWeb.Full.Csvw.Gap

  Two items of the Metadata Vocabulary that were left out of the other files:
  * §5.10.3 "Processing Transformation Definitions": the steps a processor MUST follow when a
    user directs it to apply a transformation definition.  Converting a table to the `source`
    format, fetching the script or template, and interpreting it by its `scriptFormat` are
    explicit arguments (`TransformEnv`): they belong to other specifications and to the
    user's scripting environment.
  * Appendix C "IANA Considerations": the registration of `application/csvm+json`, including
    the "magic number" rule that a valid document contains `"@context"`, then whitespace,
    colons or open square brackets, then `"http://www.w3.org/ns/csvw"`.
  Self-contained: no other module is imported.
-/

namespace Owl2Verify.SemWeb.Full.Csvw

/-! ## §5.10.3 Processing transformation definitions -/

/-- A transformation definition, reduced to the properties §5.10.3 uses.  The remaining
properties (`titles`, `targetFormat`, ...) are shown to users and not used by the steps. -/
structure TransformDef where
  /-- `url`: the location of the script or template. -/
  url : String
  /-- `scriptFormat`: how the script or template is interpreted. -/
  scriptFormat : String
  /-- `source`: the format the table is converted to first (absent or null: none). -/
  source : Option String
  deriving DecidableEq, Repr

/-- The delegated operations, over a type `Tbl` of tables and a type `Out` of results. -/
structure TransformEnv (Tbl Out : Type) where
  /-- Convert the table to the format given by `source` ("Convert the table to the format
  specified by the source property"); `none` when it cannot. -/
  convert : String → Tbl → Option Tbl
  /-- Fetch the script or template from a URL; `none` when "this does not exist". -/
  fetch : String → Option String
  /-- Apply a script or template, interpreted by the `scriptFormat`, to a table. -/
  apply : String → String → Tbl → Option Out
  /-- The script formats the implementation understands and the source formats it can convert
  to (for the SHOULD filter of the first paragraph). -/
  understands : String → Bool
  canConvertTo : String → Bool

/-- The possible outcomes. -/
inductive TransformResult (Out : Type) where
  | ok (o : Out)
  /-- "raise an error if this does not exist". -/
  | scriptMissing
  /-- A step could not be carried out (source conversion or application failed). -/
  | failed
  deriving Repr

/-- §5.10.3: "When directed by a user to transform a table using a transformation definition,
implementations MUST: 1. Convert the table to the format specified by the source property, if
this is specified and not null. 2. Fetch the script or template from the location specified by
the url property and raise an error if this does not exist. 3. Use the scriptFormat property to
determine how to interpret that script or template, and apply it to the table (or the result of
converting the table)." -/
def applyTransformation {Tbl Out : Type} (env : TransformEnv Tbl Out) (d : TransformDef)
    (t : Tbl) : TransformResult Out :=
  match (match d.source with
         | none => some t
         | some f => env.convert f t) with
  | none => .failed
  | some t' =>
    match env.fetch d.url with
    | none => .scriptMissing
    | some script =>
      match env.apply d.scriptFormat script t' with
      | some o => .ok o
      | none => .failed

/-- §5.10.3: "Implementations SHOULD filter this list to only include those transformations whose
scriptFormat they understand and can apply, and whose source property, if present, specifies a
format that the implementation can convert to." -/
def offerableTransformations {Tbl Out : Type} (env : TransformEnv Tbl Out)
    (ds : List TransformDef) : List TransformDef :=
  ds.filter fun d => env.understands d.scriptFormat &&
    (match d.source with | none => true | some f => env.canConvertTo f)

/-- Step 2: a missing script is an error whatever the other steps do. -/
theorem missing_script_is_error {Tbl Out : Type} (env : TransformEnv Tbl Out) (d : TransformDef)
    (t : Tbl) (hs : d.source = none) (hf : env.fetch d.url = none) :
    (applyTransformation env d t) matches .scriptMissing := by
  simp [applyTransformation, hs, hf]

/-- Step 1 comes first: with a source format the script is applied to the converted table. -/
theorem applies_to_converted {Tbl Out : Type} (env : TransformEnv Tbl Out) (d : TransformDef)
    (t t' : Tbl) (f : String) (script : String) (o : Out) (hs : d.source = some f)
    (hc : env.convert f t = some t') (hf : env.fetch d.url = some script)
    (ha : env.apply d.scriptFormat script t' = some o) :
    (applyTransformation env d t) matches .ok _ := by
  simp [applyTransformation, hs, hc, hf, ha]

/-! ## Appendix C: application/csvm+json -/

/-- Appendix C: the registration, as data. -/
structure MediaTypeRegistration where
  typeName : String
  subtypeName : String
  requiredParameters : List String
  optionalParameters : List String
  fileExtensions : List String
  deriving DecidableEq, Repr

/-- Appendix C: "Type name: application; Subtype name: csvm+json; Required parameters: N/A;
Optional parameters: N/A (the charset parameter is not used); File extension(s): .json". -/
def csvmJsonRegistration : MediaTypeRegistration :=
  { typeName := "application", subtypeName := "csvm+json", requiredParameters := [],
    optionalParameters := [], fileExtensions := [".json"] }

/-- The registered media type string. -/
def MediaTypeRegistration.mediaType (r : MediaTypeRegistration) : String :=
  r.typeName ++ "/" ++ r.subtypeName

example : csvmJsonRegistration.mediaType = "application/csvm+json" := by decide

/-- The characters allowed between `"@context"` and the namespace string: "one or more
whitespace, colon or open-square-bracket characters". -/
def isMagicSep (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == ':' || c == '['

/-- Is `pre` a prefix of `l`; if so the rest. -/
def dropPrefixChars : List Char → List Char → Option (List Char)
  | [], l => some l
  | _ :: _, [] => none
  | a :: as, b :: bs => if a = b then dropPrefixChars as bs else none

/-- Does the text start with the magic sequence: `"@context"`, one or more separator
characters, `"http://www.w3.org/ns/csvw"` (both with their quotation characters)? -/
def startsWithMagic (t : List Char) : Bool :=
  match dropPrefixChars "\"@context\"".toList t with
  | none => false
  | some r =>
    let r' := r.dropWhile isMagicSep
    r'.length < r.length && (dropPrefixChars "\"http://www.w3.org/ns/csvw\"".toList r').isSome

/-- Some suffix of the text starts with the magic sequence (`fuel` is the length). -/
def containsFrom : Nat → List Char → Bool
  | 0, t => startsWithMagic t
  | _ + 1, [] => startsWithMagic []
  | n + 1, c :: t => startsWithMagic (c :: t) || containsFrom n t

/-- Appendix C magic number: "a valid application/csvm+json document MUST somewhere contain the
string "@context" (including quotation characters), followed by one or more whitespace, colon or
open-square-bracket characters, followed by the string "http://www.w3.org/ns/csvw" (including
quotation characters)." -/
def containsMagic (doc : String) : Bool := containsFrom doc.toList.length doc.toList

example : containsMagic "{\"@context\": \"http://www.w3.org/ns/csvw\", \"url\": \"t.csv\"}" = true := by
  decide +kernel

example : containsMagic "{\"@context\": [\"http://www.w3.org/ns/csvw\", {\"@language\": \"en\"}]}" = true := by
  decide +kernel

example : containsMagic "{\"@context\":\"http://www.w3.org/ns/csvw\"}" = true := by decide +kernel

/-- No separator: not a registered document. -/
example : containsMagic "{\"@context\"\"http://www.w3.org/ns/csvw\"}" = false := by decide +kernel

/-- Missing quotation characters around the namespace. -/
example : containsMagic "{\"@context\": http://www.w3.org/ns/csvw}" = false := by decide +kernel

end Owl2Verify.SemWeb.Full.Csvw
