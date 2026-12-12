import Owl2Verify.SemWeb.Full.Rml.Output

/-!
  Owl2Verify.SemWeb.Full.Rml.Toy

  Part 5: a small concrete instance of the parameters, used by all worked examples.
  * Source values are JSON-like values (`JV`); the natural mapping follows the RML-IO-Registry
    convention for JSON (numbers ↦ `xsd:integer`, strings ↦ `xsd:string`, booleans ↦
    `xsd:boolean`, `null` is NULL).
  * A logical iteration is given by the results of the reference expressions the example uses,
    read off the example input by hand (JSONPath / CSV / XPath evaluation is the RML-IO-Registry's
    job, a PARAMETER here).  A reference not listed evaluates to the empty list ("missing").
  * IRI, URI and language-tag syntax use approximate checks (NOT RFC 3987 / RFC 3986 / BCP 47);
    lexical spaces are given for the datatypes the examples use.
-/

namespace Owl2Verify.SemWeb.Full.Rml.Toy

open Owl2Verify.SemWeb.Full.Rml

inductive JV where
  | num (n : Int)
  | str (s : String)
  | bool (b : Bool)
  | null
  deriving DecidableEq, Repr

def JV.lex : JV → String
  | .num n => toString n
  | .str s => s
  | .bool b => if b then "true" else "false"
  | .null => ""

def jvModel : DataModel JV where
  isNull v := v == .null
  lexical := JV.lex
  datatype
    | .num _ => xsd "integer"
    | .bool _ => xsd "boolean"
    | _ => xsd "string"
  ofString := .str
  ofTerm
    | .iri s => .str s
    | .bnode s => .str s
    | .lit l _ _ => .str l
    | .quoted .. => .null
  sameValue a b := a.lex == b.lex
  asBool
    | .bool b => some b
    | .str "true" => some true
    | .str "false" => some false
    | _ => none

theorem jvModel_lawful : jvModel.Lawful := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Approximate absolute IRI: an RFC 3986 scheme, ":", and no space, control or `<>"{}|\^``
    character.  NOT RFC 3987. -/
def approxAbsoluteIRI (s : String) : Bool :=
  let forbidden : Char → Bool := fun c =>
    c.toNat ≤ 0x20 || c == '<' || c == '>' || c == '"' || c == '{' || c == '}' || c == '|' ||
    c == '\\' || c == '^' || c == '`'
  match splitChar ':' s.toList with
  | sch :: _ :: _ =>
    match sch with
    | c :: cs => c.isAlpha && cs.all (fun d => d.isAlphanum || d == '+' || d == '-' || d == '.')
        && !s.toList.any forbidden
    | [] => false
  | _ => false

/-- Approximate absolute URI: as above and ASCII only. -/
def approxAbsoluteURI (s : String) : Bool :=
  approxAbsoluteIRI s && s.toList.all (fun c => c.toNat < 128)

/-- Approximate BCP 47 check: 1–8 letters, then `-`-separated 1–8 alphanumerics. -/
def approxLanguageTag (s : String) : Bool :=
  match splitChar '-' s.toList with
  | first :: rest => first.length ≥ 1 && first.length ≤ 8 && first.all Char.isAlpha &&
      rest.all (fun p => p.length ≥ 1 && p.length ≤ 8 && p.all Char.isAlphanum)
  | [] => false

def isDigits (l : List Char) : Bool := !l.isEmpty && l.all Char.isDigit

/-- Lexical spaces for the datatypes the examples use (XSD 1.1 Part 2); `xsd:date` only in the
    form `YYYY-MM-DD`. -/
def toyLexical (dt lex : String) : Bool :=
  if dt = xsd "boolean" then ["true", "false", "1", "0"].contains lex
  else if dt = xsd "integer" then
    match lex.toList with
    | '-' :: r => isDigits r
    | '+' :: r => isDigits r
    | r => isDigits r
  else if dt = xsd "date" then
    match splitChar '-' lex.toList with
    | [y, m, d] => y.length = 4 && m.length = 2 && d.length = 2 && isDigits (y ++ m ++ d)
    | _ => false
  else true

def toySyntax : SyntaxEnv where
  isAbsIRI := approxAbsoluteIRI
  isAbsURI := approxAbsoluteURI
  isIRI := approxAbsoluteIRI
  isLangTag := approxLanguageTag
  validatable dt := table1Datatypes.contains dt
  inLexicalSpace := toyLexical

theorem toySyntax_validatableOk : toySyntax.ValidatableOk := by
  intro dt h; simp [toySyntax, h]

/-- A logical iteration: reference expression ↦ reference value. -/
abbrev It := List (String × List JV)

def lookupRef (it : It) (r : String) : List JV := ((it.find? (·.1 = r)).map (·.2)).getD []

/-- Logical sources of an example, keyed by the `rml:path` (or class) of their source. -/
def sourceKey (ls : LogicalSource) : String :=
  match ls.source.access with
  | .filePath _ p => p
  | .other c _ => c

/-- The toy environment: `data` maps a source key to its logical iterations. -/
def mkEnv (data : List (String × List It)) (base : Option String := none)
    (fnDecls : String → Option FnDecl := fun _ => none)
    (fnImpl : String → List (String × JV) → Option (List (String × JV)) := fun _ _ => none) :
    Env It JV where
  dm := jvModel
  syn := toySyntax
  iterations ls := ((data.find? (·.1 = sourceKey ls)).map (·.2)).getD []
  noSource := []
  eval _ it r := some (lookupRef it r)
  baseIRI := base
  fnDecls := fnDecls
  fnImpl := fnImpl

/-- A logical source on a file with JSONPath. -/
def jsonSource (path iterator : String) : LogicalSource :=
  { source := { access := .filePath (some .mappingDirectory) path }
    referenceFormulation := some .jsonPath
    iterator := some iterator }

def csvSource (path : String) : LogicalSource :=
  { source := { access := .filePath none path }, referenceFormulation := some .csv }

/-- Quads of the default graph only, for compact expectations. -/
def defaultOnly (d : Dataset) : Graph := d.dflt

/-- Compare a generated graph with an expected list of triples, as sets. -/
def sameTriples (g e : List Triple) : Bool := g.all (fun t => t ∈ e) && e.all (fun t => t ∈ g)

def I (s : String) : Term := .iri s
def S (s : String) : Term := .lit s (xsd "string") none
def N (n : String) : Term := .lit n (xsd "integer") none
def T (s p o : Term) : Triple := ⟨s, p, o⟩

end Owl2Verify.SemWeb.Full.Rml.Toy
