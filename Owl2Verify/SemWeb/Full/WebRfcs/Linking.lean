import Owl2Verify.SemWeb.Full.WebRfcs.Common
/-!
  Owl2Verify.SemWeb.Full.WebRfcs.Linking

  RFC 8288 "Web Linking" (IETF Standards Track, October 2017), with its verified errata 5878
  (Appendix B.2 steps 15 - 16 act on `target_attributes`) and 5319 (`LOALPHA = %x61-7A`), and,
  as an option, the erratum held for document update 9381 (Appendix B.2 step 18: discard the
  comma between link-values).

  * Section 2: the link model (context, relation type, target, target attributes); relation
    types registered and extension, their syntax and case-insensitive comparison.
  * Section 3: the `Link` field ABNF (`Link = #link-value`, `link-value`, `link-param`) with the
    RFC 7230 rules it imports (`token`, `quoted-string`, `OWS`, `BWS`, `RWS`, the recipient form of
    the `#rule`), as an exact parser `parseLinkField`; the normative reading of a link-value
    into links (3.1 target, 3.2 context and `anchor`, 3.3 `rel`, `rev` and multiple relation
    types, 3.4 target attributes, `title*` and `*` extension attributes); sender constraints.
  * Appendix B: the non-normative total algorithms B.1 - B.4.

  Delegated pieces are fields of `Delegates`: URI-Reference and URI syntax (RFC 3986), relative
  resolution (RFC 3986 5.2), RFC 8187 decoding, Language-Tag (RFC 5646), media-query-list (CSS)
  and media types (RFC 6838).  `refDelegates` is a small reference instance used by the examples
  (its resolver and URI checks are simplified; its RFC 8187 decoder handles UTF-8 and
  ISO-8859-1).
-/

namespace Owl2Verify.SemWeb.Full.WebRfcs.Linking

open Owl2Verify.SemWeb.Full.WebRfcs

/-! ## Delegated specifications -/

/-- The pieces RFC 8288 takes from other documents. -/
structure Delegates where
  /-- RFC 3986 4.1 `URI-reference`. -/
  isUriReference : List Char → Bool
  /-- RFC 3986 3 `URI` (absolute, with scheme). -/
  isURI : List Char → Bool
  /-- RFC 3986 5.2 relative resolution: base, reference ↦ target. -/
  resolve : List Char → List Char → List Char
  /-- RFC 8187 3.2 `ext-value` decoding: the value and the language tag (if any). -/
  decodeExtValue : List Char → Option (List Char × Option (List Char))
  /-- RFC 5646 `Language-Tag`. -/
  isLanguageTag : List Char → Bool
  /-- CSS `media-query-list`. -/
  isMediaQueryList : List Char → Bool
  /-- RFC 6838 `type-name "/" subtype-name`. -/
  isMediaType : List Char → Bool

/-! ## RFC 7230 rules imported by 1.1 -/

/-- RFC 7230 3.2.6 `tchar`. -/
def isTchar (c : Char) : Bool :=
  c == '!' || c == '#' || c == '$' || c == '%' || c == '&' || c == '\'' || c == '*' ||
  c == '+' || c == '-' || c == '.' || c == '^' || c == '_' || c == '`' || c == '|' || c == '~' ||
  isDIGIT c || isALPHA c

/-- RFC 7230 3.2.6 `token = 1*tchar`. -/
def isToken (l : List Char) : Bool := !l.isEmpty && l.all isTchar

/-- RFC 7230 3.2.6 `obs-text = %x80-FF`. -/
def isObsText (c : Char) : Bool := 0x80 ≤ c.toNat && c.toNat ≤ 0xFF

/-- RFC 7230 3.2.6 `qdtext = HTAB / SP / %x21 / %x23-5B / %x5D-7E / obs-text`. -/
def isQdtext (c : Char) : Bool :=
  isHTAB c || isSP c || c.toNat = 0x21 || (0x23 ≤ c.toNat && c.toNat ≤ 0x5B) ||
  (0x5D ≤ c.toNat && c.toNat ≤ 0x7E) || isObsText c

/-- RFC 7230 3.2.3 `OWS = *( SP / HTAB )` (and `BWS = OWS`): skip it. -/
def skipOWS : List Char → List Char
  | c :: r => if isSP c || isHTAB c then skipOWS r else c :: r
  | [] => []

/-- `1*tchar`, longest prefix. -/
def spanToken : List Char → List Char × List Char
  | c :: r => if isTchar c then let p := spanToken r; (c :: p.1, p.2) else ([], c :: r)
  | [] => ([], [])

/-- RFC 7230 3.2.6 `quoted-string = DQUOTE *( qdtext / quoted-pair ) DQUOTE`,
`quoted-pair = "\" ( HTAB / SP / VCHAR / obs-text )`, after the opening DQUOTE; returns the
unquoted value ("after any necessary unquoting"). -/
def parseQuotedBody : List Char → Option (List Char × List Char)
  | '"' :: r => some ([], r)
  | '\\' :: c :: r =>
    if isHTAB c || isSP c || isVCHAR c || isObsText c then
      (parseQuotedBody r).map fun p => (c :: p.1, p.2) else none
  | c :: r => if isQdtext c then (parseQuotedBody r).map fun p => (c :: p.1, p.2) else none
  | [] => none

/-! ## 2 Links -/

/-- 2.1: "There are two kinds of relation types: registered and extension." -/
inductive RelationType where
  | registered (name : List Char)
  | extension (uri : List Char)
  deriving DecidableEq, Repr

/-- 3.3 `reg-rel-type = LOALPHA *( LOALPHA / DIGIT / "." / "-" )`. -/
def isRegRelType : List Char → Bool
  | c :: r => isLOALPHA c && r.all (fun x => isLOALPHA x || isDIGIT x || x == '.' || x == '-')
  | [] => false

/-- 3.3 `relation-type = reg-rel-type / ext-rel-type`, `ext-rel-type = URI`.  A string that is
neither has no relation type. -/
def classifyRelType (d : Delegates) (s : List Char) : Option RelationType :=
  if isRegRelType s then some (.registered s)
  else if d.isURI s then some (.extension s)
  else none

/-- 2.1.1 registered names "MUST be compared character by character in a case-insensitive
fashion"; 2.1.2 extension types "MUST be compared as strings ... in a case-insensitive fashion,
character by character".  A registered type never equals an extension type. -/
def RelationType.eqv : RelationType → RelationType → Bool
  | .registered a, .registered b => ciEq a b
  | .extension a, .extension b => ciEq a b
  | _, _ => false

/-- 2: "a link is a typed connection between two resources and is comprised of: a link
context, a link relation type, a link target, and optionally, target attributes".  The context
is `none` when it is "anonymous" (3.2). -/
structure Link where
  context : Option (List Char)
  relType : RelationType
  target : List Char
  attrs : List (List Char × List Char)
  deriving DecidableEq, Repr

/-- 2.2: "The names of target attributes ... MUST be compared in a case-insensitive fashion". -/
def attrNameEq (a b : List Char) : Bool := ciEq a b

/-- 2.2: target attribute names "SHOULD conform to the token rule, but SHOULD NOT include any of
the characters "%", "'", or "*"". -/
def recommendedAttrName (n : List Char) : Bool :=
  isToken n && !(n.any fun c => c == '%' || c == '\'' || c == '*')

/-- 2 "the relative ordering of links ... is not specified or significant": two link lists are
equivalent when each contains the other's links (up to case-insensitive relation types). -/
def sameLinks (a b : List Link) : Bool :=
  a.all (fun x => b.any fun y => x.context == y.context && x.target == y.target &&
    x.relType.eqv y.relType && x.attrs == y.attrs) &&
  b.all (fun y => a.any fun x => x.context == y.context && x.target == y.target &&
    x.relType.eqv y.relType && x.attrs == y.attrs)

/-! ## 3 The Link header field: syntax -/

/-- 3 `link-param = token BWS [ "=" BWS ( token / quoted-string ) ]`: the value, if any, keeps
which form it was written in. -/
inductive ParamValue where
  | token (t : List Char)
  | quoted (unquoted : List Char)
  deriving DecidableEq, Repr

/-- "Individual link-params specify their syntax in terms of the value after any necessary
unquoting": both forms denote the same string ("x=y" and "x="y"" are equivalent). -/
def ParamValue.value : ParamValue → List Char
  | .token t => t
  | .quoted q => q

/-- A `link-param`. -/
structure LinkParam where
  name : List Char
  value : Option ParamValue
  deriving DecidableEq, Repr

/-- 3 `link-value = "<" URI-Reference ">" *( OWS ";" OWS link-param )`. -/
structure LinkValue where
  target : List Char
  params : List LinkParam
  deriving DecidableEq, Repr

/-- `link-param` (after `OWS ";" OWS`). -/
def parseLinkParam (l : List Char) : Option (LinkParam × List Char) :=
  let (name, r) := spanToken l
  if name.isEmpty then none else
  match skipOWS r with
  | '=' :: r1 =>
    match skipOWS r1 with
    | '"' :: r2 => (parseQuotedBody r2).map fun p => ({ name := name, value := some (.quoted p.1) }, p.2)
    | r2 =>
      let (v, r3) := spanToken r2
      if v.isEmpty then none else some ({ name := name, value := some (.token v) }, r3)
  | _ => some ({ name := name, value := none }, r)

/-- `*( OWS ";" OWS link-param )` (fuel = length). -/
def parseParams : Nat → List Char → Option (List LinkParam × List Char)
  | 0, l => some ([], l)
  | f + 1, l =>
    match skipOWS l with
    | ';' :: r =>
      match parseLinkParam (skipOWS r) with
      | some (p, r') => (parseParams f r').map fun q => (p :: q.1, q.2)
      | none => none
    | _ => some ([], l)

/-- Split at the first `>`. -/
def splitGt : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | '>' :: r => ([], some r)
  | c :: r => let p := splitGt r; (c :: p.1, p.2)

/-- `link-value`. -/
def parseLinkValue (d : Delegates) : List Char → Option (LinkValue × List Char)
  | '<' :: r =>
    match splitGt r with
    | (u, some rest) =>
      if d.isUriReference u then
        (parseParams rest.length rest).map fun p => ({ target := u, params := p.1 }, p.2)
      else none
    | (_, none) => none
  | _ => none

/-- The recipient form of the RFC 7230 7 list rule `#element => [ ( "," / element ) *( OWS ","
[ OWS element ] ) ]` ("a recipient MUST accept empty list elements"), for `Link =
#link-value`, after the first item (fuel = length). -/
def parseListTail (d : Delegates) : Nat → List Char → Option (List LinkValue)
  | 0, l => if (skipOWS l).isEmpty then some [] else none
  | f + 1, l =>
    match skipOWS l with
    | [] => some []
    | ',' :: r =>
      match skipOWS r with
      | '<' :: r' =>
        match parseLinkValue d ('<' :: r') with
        | some (v, rest) => (parseListTail d f rest).map (v :: ·)
        | none => none
      | r' => parseListTail d f r'
    | _ => none

/-- 3 `Link = #link-value`: the field value parsed exactly by the grammar (`none` if it does
not match).  Leading OWS is allowed as part of the field-value framing. -/
def parseLinkField (d : Delegates) (v : List Char) : Option (List LinkValue) :=
  match skipOWS v with
  | [] => some []
  | ',' :: r => parseListTail d r.length (',' :: r)
  | l =>
    match parseLinkValue d l with
    | some (x, rest) => (parseListTail d rest.length rest).map (x :: ·)
    | none => none

/-! ## 3.1 - 3.4 From a link-value to links -/

/-- First parameter with the given (case-insensitive) name. -/
def firstParam (ps : List LinkParam) (n : String) : Option LinkParam :=
  ps.find? fun p => ciEq p.name n.toList

/-- Split on `1*SP` (3.3 `relation-type *( 1*SP relation-type )`), dropping empty pieces. -/
def splitSP (l : List Char) : List (List Char) :=
  (l.splitOn ' ').filter (fun x => !x.isEmpty)

/-- 3.3: the relation types of a link-value: from the first `rel` ("occurrences after the first
MUST be ignored by parsers"); `none` when there is no `rel` ("The rel parameter MUST be
present") or a member is not a relation type. -/
def relTypesOf (d : Delegates) (lv : LinkValue) : Option (List RelationType) :=
  match firstParam lv.params "rel" with
  | some p =>
    let names := splitSP ((p.value.map ParamValue.value).getD [])
    names.foldr (fun n acc => match classifyRelType d n, acc with
      | some t, some ts => some (t :: ts)
      | _, _ => none) (some [])
  | none => none

/-- Names whose later occurrences are ignored: 3.3 `rel`; 3.4.1 `media` ("occurrences after
the first MUST be ignored by parsers"), `title`, `title*`, `type`.  `anchor` (3.2) is not
given a cardinality by the text; the first one is used (Observation 9). -/
def singleValued (n : List Char) : Bool :=
  ciEq n "rel".toList || ciEq n "anchor".toList || ciEq n "media".toList ||
  ciEq n "title".toList || ciEq n "title*".toList || ciEq n "type".toList

/-- Drop later occurrences of single-valued parameters (fuel-free: structural on the list,
keeping the names already seen). -/
def keepFirsts : List (List Char) → List LinkParam → List LinkParam
  | _, [] => []
  | seen, p :: r =>
    if singleValued p.name && seen.any (ciEq p.name) then keepFirsts seen r
    else p :: keepFirsts (lowerL p.name :: seen) r

/-- 3.4.1 / 3.4.2: the `*` forms.  "If both the title and title* link-params appear in a link,
applications SHOULD use the title* link-param's value"; for extension attributes "When both
forms are present, they SHOULD be considered to be the same target attribute; applications
SHOULD use the value of the name ending in "*" (after [RFC8187] decoding) but MAY fall back to
the other value if there is an error in decoding it".  Here: a decodable `x*` replaces every
`x` and is renamed `x`; an undecodable `x*` is dropped (fallback). -/
def applyStarForms (d : Delegates) (attrs : List (List Char × List Char)) :
    List (List Char × List Char) :=
  let isStar (n : List Char) : Bool := n.getLast? == some '*'
  let base (n : List Char) : List Char := n.dropLast
  let decodedStars : List (List Char × List Char) := attrs.filterMap fun a =>
    if isStar a.1 then (d.decodeExtValue a.2).map fun v => (base a.1, v.1) else none
  let replaced (n : List Char) : Bool := decodedStars.any fun s => attrNameEq s.1 n
  attrs.filterMap fun a =>
    if isStar a.1 then (d.decodeExtValue a.2).map fun v => (base a.1, v.1)
    else if replaced a.1 then none else some a

/-- 3.4: target attributes of a link-value: every parameter other than `rel` and `anchor`
("Other link-params are link-extensions and are to be considered as target attributes"), with
the cardinality rules of 3.4.1 applied, names lower-cased (they are case-insensitive), values
unquoted, then the `*` forms.  `rev` is kept as an attribute (Observation 8). -/
def targetAttrs (d : Delegates) (lv : LinkValue) : List (List Char × List Char) :=
  let ps := (keepFirsts [] lv.params).filter fun p =>
    !(ciEq p.name "rel".toList || ciEq p.name "anchor".toList)
  applyStarForms d (ps.map fun p => (lowerL p.name, (p.value.map ParamValue.value).getD []))

/-- 3.1 - 3.4: the links conveyed by one link-value.
* 3.1 "If the URI-Reference is relative, parsers MUST resolve it as per [RFC3986], Section 5.
  Note that any base IRI appearing in the message's content is not applied": the base is the
  retrieval URI `base`.
* 3.2 "By default, the context of a link conveyed in the Link header field is the URL of the
  representation it is associated with" (`ctx`, `none` when anonymous); "When present, the
  anchor parameter overrides this ... If the anchor parameter's value is a relative URI,
  parsers MUST resolve it".
* 3.3 "The rel parameter can ... contain multiple link relation types.  When this occurs, it
  establishes multiple links that share the same context, target, and target attributes."
A link-value without a (valid) `rel` conveys no link. -/
def linksOfValue (d : Delegates) (base : List Char) (ctx : Option (List Char)) (lv : LinkValue) :
    List Link :=
  let target := d.resolve base lv.target
  let context := match firstParam lv.params "anchor" with
    | some p => some (d.resolve base ((p.value.map ParamValue.value).getD []))
    | none => ctx
  match relTypesOf d lv with
  | some ts => ts.map fun t => { context := context, relType := t, target := target, attrs := targetAttrs d lv }
  | none => []

/-- The links of a whole field value (`none` if the value does not match the grammar). -/
def linksOfField (d : Delegates) (base : List Char) (ctx : Option (List Char)) (v : List Char) :
    Option (List Link) :=
  (parseLinkField d v).map fun lvs => lvs.flatMap (linksOfValue d base ctx)

/-- 3.2: "link applications MUST NOT process the link without applying the anchor": an
application that does not accept a changed context drops the whole link-value. -/
def linksIgnoringAnchored (d : Delegates) (base : List Char) (ctx : Option (List Char))
    (lv : LinkValue) : List Link :=
  if (firstParam lv.params "anchor").isSome then [] else linksOfValue d base ctx lv

/-- 3.3 `rev`: "a link from A to B with REL="X" expresses the same relationship as a link from
B to A with REV="X"".  The reverse reading of a `rev` value (deprecated). -/
def revLinks (d : Delegates) (base : List Char) (ctx : Option (List Char)) (lv : LinkValue) :
    List Link :=
  match firstParam lv.params "rev", ctx with
  | some p, some c =>
    let names := splitSP ((p.value.map ParamValue.value).getD [])
    names.filterMap fun n => (classifyRelType d n).map fun t =>
      { context := some (d.resolve base lv.target), relType := t, target := c, attrs := [] }
  | _, _ => []

/-! ## Sender requirements (3.3, 3.4.1) -/

/-- The value of a parameter needs quoting when it is not a token. -/
def needsQuote (v : List Char) : Bool := !isToken v

/-- Sender requirements on one link-value:
* 3.3 "The rel parameter MUST be present but MUST NOT appear more than once";
* 3.3 relation types match `relation-type`; "extension relation types are REQUIRED to be
  absolute URIs in Link header fields and MUST be quoted when they contain characters not
  allowed in tokens" (a token value cannot contain such characters, so the grammar already
  enforces the quoting);
* 3.4.1 "There MUST NOT be more than one media attribute"; its value "MUST be quoted if it
  contains a semicolon (";") or comma (",")"; "The title attribute MUST NOT appear more than
  once"; "The title* link-param MUST NOT appear more than once"; "The type attribute MUST NOT
  appear more than once";
* the delegated value syntaxes: `anchor` URI-Reference, `hreflang` Language-Tag, `media`
  media-query-list, `type` type-name "/" subtype-name. -/
def senderOk (d : Delegates) (lv : LinkValue) : Bool :=
  let named (n : String) := lv.params.filter fun p => ciEq p.name n.toList
  let vals (n : String) := (named n).map fun p => (p.value.map ParamValue.value).getD []
  (named "rel").length == 1 && (named "media").length ≤ 1 && (named "title").length ≤ 1 &&
  (named "title*").length ≤ 1 && (named "type").length ≤ 1 &&
  (relTypesOf d lv).isSome &&
  (named "media").all (fun p => match p.value with
    | some (.token v) => !(v.any fun c => c == ';' || c == ',')
    | _ => true) &&
  (vals "anchor").all d.isUriReference && (vals "hreflang").all d.isLanguageTag &&
  (vals "media").all d.isMediaQueryList && (vals "type").all d.isMediaType

/-- The sender requirements as a proposition. -/
def SenderOk (d : Delegates) (lv : LinkValue) : Prop := senderOk d lv = true

/-- Rendering of a link-value (token when possible, else quoted with `\` before `"` and `\`). -/
def renderParamValue (v : List Char) : List Char :=
  if isToken v then v
  else '"' :: v.flatMap (fun c => if c == '"' || c == '\\' then ['\\', c] else [c]) ++ ['"']

/-- Render a link-value. -/
def renderLinkValue (lv : LinkValue) : List Char :=
  '<' :: lv.target ++ '>' :: lv.params.flatMap fun p =>
    "; ".toList ++ p.name ++ match p.value with
      | some v => '=' :: renderParamValue v.value
      | none => []

/-- Render a list of link-values as one field value. -/
def renderLinkField : List LinkValue → List Char
  | [] => []
  | [x] => renderLinkValue x
  | x :: r => renderLinkValue x ++ ", ".toList ++ renderLinkField r

/-! ## Appendix B: algorithms for parsing Link header fields (non-normative) -/

/-- A link object of Appendix B: target, relation type (a string), context (null = `none`),
target attributes. -/
structure BLink where
  target : List Char
  relType : List Char
  context : Option (List Char)
  attrs : List (List Char × List Char)
  deriving DecidableEq, Repr

/-- B.4 Parsing a Quoted String: "1. Let output be an empty string.  2. If the first character
of input is not DQUOTE, return output.  3. Discard the first character.  4. While input has
content: 1. If the first character is a backslash: discard it; if there is no more input,
return output; else consume the first character and append it.  2. Else, if the first
character is DQUOTE, discard it and return output.  3. Else, consume the first character and
append it.  5. Return output." -/
def b4Body : List Char → List Char × List Char
  | [] => ([], [])
  | '\\' :: [] => ([], [])
  | '\\' :: c :: r => let p := b4Body r; (c :: p.1, p.2)
  | '"' :: r => ([], r)
  | c :: r => let p := b4Body r; (c :: p.1, p.2)

/-- B.4 entry point. -/
def b4 : List Char → List Char × List Char
  | '"' :: r => b4Body r
  | l => ([], l)

/-- "up to but not including the first BWS, "=", ";", or "," character, or up to the end". -/
def spanName : List Char → List Char × List Char
  | c :: r =>
    if isSP c || isHTAB c || c == '=' || c == ';' || c == ',' then ([], c :: r)
    else let p := spanName r; (c :: p.1, p.2)
  | [] => ([], [])

/-- "consume the contents up to but not including the first ";" or "," character, or up to the
end of input". -/
def spanUnquoted : List Char → List Char × List Char
  | c :: r => if c == ';' || c == ',' then ([], c :: r) else let p := spanUnquoted r; (c :: p.1, p.2)
  | [] => ([], [])

/-- B.3 Parsing Parameters (fuel = length).  Step 7.5: a `*` name's value is decoded per RFC 8187;
"Continue processing input if an unrecoverable error is encountered" (the raw value is kept). -/
def b3 (d : Delegates) : Nat → List Char → List (List Char × List Char) × List Char
  | 0, l => ([], l)
  | f + 1, l =>
    match skipOWS l with
    | ';' :: r =>
      let (name, r1) := spanName (skipOWS r)
      let r2 := skipOWS r1
      let (value, r3) : List Char × List Char := match r2 with
        | '=' :: r2' =>
          let r2'' := skipOWS r2'
          let (v, r4) := match r2'' with
            | '"' :: _ => b4 r2''
            | _ => spanUnquoted r2''
          let v' := if name.getLast? == some '*' then
              ((d.decodeExtValue v).map (·.1)).getD v else v
          (v', r4)
        | _ => ([], r2)
      let entry := (lowerL name, value)
      let r5 := skipOWS r3
      match r5 with
      | [] => ([entry], [])
      | ',' :: _ => ([entry], r5)
      | _ => let p := b3 d f r5; (entry :: p.1, p.2)
    | l' => ([], l')

/-- B.2 step 14: target attributes from the parameters. -/
def b2Attrs : List (List Char × List Char) → List (List Char × List Char) → List (List Char × List Char)
  | acc, [] => acc
  | acc, (n, v) :: r =>
    if n == "rel".toList || n == "anchor".toList then b2Attrs acc r
    else if (n == "media".toList || n == "title".toList || n == "title*".toList || n == "type".toList) &&
        acc.any (fun a => a.1 == n) then b2Attrs acc r
    else b2Attrs (acc ++ [(n, v)]) r

/-- B.2 steps 15 - 16 as corrected by erratum 5878 (on `target_attributes`); `supportsStar`
says whether the implementation "choose[s] to support an internationalised form of a
parameter named base_param_name". -/
def b2Star (supportsStar : List Char → Bool) (ta : List (List Char × List Char)) :
    List (List Char × List Char) :=
  let stars := (ta.filter fun a => a.1.getLast? == some '*').map (·.1)
  stars.foldl (fun acc s =>
    let base := s.dropLast
    if !supportsStar base then acc.filter fun a => a.1 != s
    else (acc.filter fun a => a.1 != base).map fun a => if a.1 == s then (base, a.2) else a) ta

/-- B.2 Parsing a Link Field Value (fuel = length), with the erratum 9381 step 18 as an option
("If field_value begins with a comma (","), discard that character"). -/
def b2 (d : Delegates) (supportsStar : List Char → Bool) (step18 : Bool) (base : List Char)
    (ctxUrl : Option (List Char)) : Nat → List Char → List BLink
  | 0, _ => []
  | f + 1, fv =>
    match skipOWS fv with
    | '<' :: r =>
      match splitGt r with
      | (_, none) => []
      | (targetString, some r1) =>
        let (params, r2) := b3 d r1.length r1
        let targetUri := d.resolve base targetString
        let relations := ((params.find? fun p => p.1 == "rel".toList).map (·.2)).getD []
        let relTypes := (relations.splitOn ' ').filter (fun x => !x.isEmpty)
        let contextString : Option (List Char) :=
          match params.find? fun p => p.1 == "anchor".toList with
          | some p => some p.2
          | none => ctxUrl
        let contextUri := contextString.map (d.resolve base)
        let ta := b2Star supportsStar (b2Attrs [] params)
        let links := relTypes.map fun t =>
          { target := targetUri, relType := lowerL t, context := contextUri, attrs := ta : BLink }
        let r3 := if step18 then (match r2 with | ',' :: x => x | x => x) else r2
        links ++ b2 d supportsStar step18 base ctxUrl f r3
    | _ => []

/-- B.1 Parsing a Header Set for Links: the field values whose name is a case-insensitive match
for "link", each parsed with B.2. -/
def b1 (d : Delegates) (supportsStar : List Char → Bool) (step18 : Bool) (base : List Char)
    (ctxUrl : Option (List Char)) (headers : List (List Char × List Char)) : List BLink :=
  (headers.filter fun h => ciEq h.1 "link".toList).flatMap fun h =>
    b2 d supportsStar step18 base ctxUrl (h.2.length + 1) h.2

/-! ## A reference instance of the delegated pieces (simplified; used by the examples) -/

/-- RFC 3986 characters (unreserved, reserved, `%`): an approximation of `URI-reference` that
checks the character set only. -/
def refIsUriReference (l : List Char) : Bool :=
  l.all fun c => isUnreserved c || isReserved c || c == '%'

/-- `scheme ":"` prefix check: `ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ) ":"`. -/
def hasScheme : List Char → Bool
  | c :: r =>
    isALPHA c &&
    (match r.span (fun x => isALPHA x || isDIGIT x || x == '+' || x == '-' || x == '.') with
     | (_, ':' :: _) => true
     | _ => false)
  | [] => false

/-- Approximation of `URI`: a scheme and RFC 3986 characters. -/
def refIsURI (l : List Char) : Bool := hasScheme l && refIsUriReference l

/-- Scheme and authority part of an absolute URI with `//` ("http://host"). -/
def schemeAuthority (b : List Char) : List Char :=
  let (sch, rest) := b.span (· != ':')
  match rest with
  | ':' :: '/' :: '/' :: r => sch ++ "://".toList ++ r.takeWhile (· != '/')
  | ':' :: _ => sch ++ [':']
  | _ => []

/-- Simplified RFC 3986 5.2 resolution: absolute references unchanged; `//`, `/`, `?`, `#`
and relative-path references merged with the base (no dot-segment removal). -/
def refResolve (b r : List Char) : List Char :=
  if hasScheme r then r
  else match r with
    | '/' :: '/' :: _ => (b.takeWhile (· != ':')) ++ ':' :: r
    | '/' :: _ => schemeAuthority b ++ r
    | '#' :: _ => b.takeWhile (· != '#') ++ r
    | '?' :: _ => b.takeWhile (fun c => c != '?' && c != '#') ++ r
    | [] => b.takeWhile (· != '#')
    | _ =>
      let path := b.takeWhile (fun c => c != '?' && c != '#')
      (path.reverse.dropWhile (· != '/')).reverse ++ r

/-- Percent-decoding to octets (RFC 8187 `value-chars = *( pct-encoded / attr-char )`). -/
def pctDecode : List Char → Option (List Nat)
  | [] => some []
  | '%' :: a :: b :: r =>
    if isHEXDIG a && isHEXDIG b then (pctDecode r).map ((hexVal a * 16 + hexVal b) :: ·) else none
  | c :: r =>
    -- attr-char = ALPHA / DIGIT / "!" / "#" / "$" / "&" / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~"
    if isALPHA c || isDIGIT c || "!#$&+-.^_`|~".toList.contains c then (pctDecode r).map (c.toNat :: ·)
    else none

/-- RFC 8187 3.2.1 `ext-value = charset "'" [ language ] "'" value-chars`, charset "UTF-8" or
"ISO-8859-1" (case-insensitive). -/
def refDecodeExtValue (v : List Char) : Option (List Char × Option (List Char)) :=
  match v.splitOn '\'' with
  | [cs, lang, chars] =>
    match pctDecode chars with
    | some octets =>
      let langOpt := if lang.isEmpty then none else some lang
      if ciEq cs "utf-8".toList then
        (utf8Decode octets).map fun cps => (cps.map Char.ofNat, langOpt)
      else if ciEq cs "iso-8859-1".toList then some (octets.map Char.ofNat, langOpt)
      else none
    | none => none
  | _ => none

/-- The reference instance. -/
def refDelegates : Delegates where
  isUriReference := refIsUriReference
  isURI := refIsURI
  resolve := refResolve
  decodeExtValue := refDecodeExtValue
  isLanguageTag := fun l => !l.isEmpty && l.all (fun c => isALPHA c || isDIGIT c || c == '-')
  isMediaQueryList := fun l => !l.isEmpty
  isMediaType := fun l => match l.splitOn '/' with
    | [a, b] => isToken a && isToken b
    | _ => false

end Owl2Verify.SemWeb.Full.WebRfcs.Linking
