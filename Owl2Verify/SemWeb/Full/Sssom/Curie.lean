import Owl2Verify.SemWeb.Full.Sssom.Schema
/-!
  Owl2Verify.SemWeb.Full.Sssom.Curie

  Identifiers (specification, "The SSSOM data model", section "Identifiers"; SSSOM/TSV
  "Identifiers"): CURIEs, the `curie_map` (a dictionary from prefix names to IRI prefixes),
  the built-in prefixes, expansion and contraction, `NonRelativeURI` and NCName.

  Simplifications (stated in the coverage file): the RFC 3986 `URI` production is reduced to
  its scheme part (`scheme ":" rest`, the rest unchecked), and NCName (Namespaces in XML §2)
  is checked on ASCII characters, every non-ASCII character being admitted as a name
  character.
-/

namespace Owl2Verify.SemWeb.Full.Sssom

/-- A prefix map, as the `curie_map` slot: prefix name to IRI prefix. -/
abbrev PrefixMap := List (String × String)

/-- Look up a prefix name. -/
def lookupPrefix (pm : PrefixMap) (p : String) : Option String :=
  (pm.find? (fun e => e.1 == p)).map Prod.snd

/-- A CURIE split into prefix name and local part (at the first `:`). -/
def splitCurie (s : String) : Option (String × String) :=
  (splitFirst ':' (toL s)).map fun (a, b) => (String.ofList a, String.ofList b)

/-- The prefix map used to resolve CURIEs of a set: its `curie_map`, then the built-in
prefixes ("they MAY be omitted from the curie_map"). -/
def effectivePrefixes (cm : PrefixMap) : PrefixMap := cm ++ builtinPrefixes

/-- Expand a CURIE with a prefix map. -/
def expandCurie (pm : PrefixMap) (s : String) : Option String :=
  match splitCurie s with
  | none => none
  | some (p, l) => (lookupPrefix pm p).map (· ++ l)

/-- "all CURIEs MUST be unambiguously resolvable into corresponding full-length IRIs without
requiring any external resources": resolvable with the set's `curie_map` and the built-in
prefixes. -/
def curieResolvable (cm : PrefixMap) (s : String) : Bool := (expandCurie (effectivePrefixes cm) s).isSome

/-- "If they are not omitted, they MUST point to the same IRI prefixes as in the
aforementioned table." -/
def builtinsConsistent (cm : PrefixMap) : Bool :=
  cm.all fun (p, i) => match lookupPrefix builtinPrefixes p with
    | none => true
    | some j => i == j

/-- `prefix_name` is the `key` of `prefix`: no prefix name is declared twice (a dictionary). -/
def prefixNamesUnique (cm : PrefixMap) : Bool := (cm.map Prod.fst).Nodup

/-! ## NCName and URIs -/

/-- NCName start character (ASCII letters, `_`; non-ASCII admitted). -/
def ncStart (c : Char) : Bool := isAlphaC c || c == '_' || c.toNat ≥ 128

/-- NCName character. -/
def ncChar (c : Char) : Bool := ncStart c || isDigitC c || c == '-' || c == '.'

/-- XML "non-colonized name" (simplified, see the module comment). -/
def isNCName (s : String) : Bool :=
  match (toL s) with
  | [] => false
  | c :: cs => ncStart c && cs.all ncChar

/-- RFC 3986 `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )`. -/
def isScheme : List Char → Bool
  | [] => false
  | c :: cs => isAlphaC c && cs.all (fun x => isAlphaC x || isDigitC x || x == '+' || x == '-' || x == '.')

/-- `NonRelativeURI`: "a string that matches the production of the URI rule ... this
specifically excludes relative URI references, which do not start with a scheme component".
Simplified to: a scheme followed by `:`. -/
def isNonRelativeURI (s : String) : Bool :=
  match splitFirst ':' (toL s) with
  | none => false
  | some (sch, _) => isScheme sch

/-- Contract an IRI with a prefix map: the first declaration whose IRI prefix starts the IRI
(the specification does not say which declaration to use when several apply). -/
def contract (pm : PrefixMap) (iri : String) : Option String :=
  match pm.find? (fun (_, i) => isPrefixL (toL i) (toL iri)) with
  | none => none
  | some (p, i) => (dropPrefixL (toL i) (toL iri)).map fun rest => p ++ ":" ++ String.ofList rest

/-- The value `sssom:NoTermFound` (CURIE) and its expansion. -/
def noTermFound : String := "sssom:NoTermFound"
def noTermFoundIri : String := "https://w3id.org/sssom/NoTermFound"

/-- A value denotes `sssom:NoTermFound` (as CURIE, or as IRI). -/
def isNoTermFound (cm : PrefixMap) (v : String) : Bool :=
  v == noTermFoundIri || expandCurie (effectivePrefixes cm) v == some noTermFoundIri

/-! ## Checks: the `NonRelativeURI` examples of the schema -/

example : isNonRelativeURI "https://example.org/path/to/file.txt#L4" = true := by decide +kernel
example : isNonRelativeURI "urn:oasis:names:tc:entity:xmlns:xml:catalog" = true := by decide +kernel
example : isNonRelativeURI "ldap://example.org/cn=Alice,dc=example,dc=org?mail" = true := by decide +kernel
example : isNonRelativeURI "mailto:alice@example.org" = true := by decide +kernel
/-- Invalid: "a relative URI (path only, no scheme)". -/
example : isNonRelativeURI "file.txt" = false := by decide +kernel
/-- Invalid: "though it appears to be an absolute path, it is a relative URI". -/
example : isNonRelativeURI "/path/to/file.txt" = false := by decide +kernel
/-- Invalid: "it has no scheme and is therefore a relative URI". -/
example : isNonRelativeURI "//example.org/path/to/file.txt" = false := by decide +kernel

example : expandCurie (effectivePrefixes []) "skos:exactMatch" =
    some "http://www.w3.org/2004/02/skos/core#exactMatch" := by decide +kernel
example : curieResolvable [] "HP:0009894" = false := by decide +kernel
example : curieResolvable [("HP", "http://purl.obolibrary.org/obo/HP_")] "HP:0009894" = true := by
  decide +kernel
example : contract [("HP", "http://purl.obolibrary.org/obo/HP_")]
    "http://purl.obolibrary.org/obo/HP_0009894" = some "HP:0009894" := by decide +kernel
example : builtinsConsistent [("skos", "http://example.org/")] = false := by decide +kernel
example : isNoTermFound [] "sssom:NoTermFound" = true := by decide +kernel
example : isNCName "ext_fooable" = true ∧ isNCName "ext:foo" = false ∧ isNCName "1abc" = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Sssom
