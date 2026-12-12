/-
HTML+RDFa 1.1 - Second Edition, part 2: the RDFa Core 1.1 processing sequence that HTML+RDFa
extends, written so that each extension of HTML+RDFa §3.1 is a switch of the host rules.

HTML+RDFa §3: "This section specifies changes to the attributes and processing model defined in
RDFa Core 1.1". The changes hook into RDFa Core §7.5 at named places (step 3, "immediately after
processing step 4", steps 5 and 6, step 11 "immediately after sub-step 2", after the Sequence).
To state them, this file contains a stand-in for RDFa Core §7.4 (CURIE and IRI processing) and
§7.5 (the Sequence, steps 1-13). The complete translation of RDFa Core is the separate module
`Owl2Verify.SemWeb.Full.Rdfa`, which may not be imported here; the stand-in omits what HTML+RDFa
does not touch: lists (`@inlist`, list mappings, step 14), blank-node predicates, the
processor-graph messages of RDFa Core other than the one HTML+RDFa adds, and the
"unresolved term/CURIE" warnings.
-/
import Owl2Verify.SemWeb.Full.HtmlRdfa.Base

namespace Owl2Verify.SemWeb.Full.HtmlRdfa

/-! ## IRI mappings, term mappings and CURIE processing (RDFa Core §6, §7.4, stand-in) -/

/-- A list of IRI mappings (prefix, IRI) or of term mappings (term, IRI); the first entry with a
given key wins. -/
abbrev Mappings := List (Str × IRI)

def lookupM (m : Mappings) (k : Str) : Option IRI :=
  match m.find? (fun p => p.1 == k) with | some p => some p.2 | none => none

/-- RDFa Core §7.5 step 3: "an IRI mapping will simply overwrite any current mapping in the list
that has the same name". -/
def setM (m : Mappings) (k : Str) (v : IRI) : Mappings := (k, v) :: m.filter (fun p => p.1 != k)

/-- The scope in which an attribute value is evaluated. -/
structure Scope where
  base : IRI
  mappings : Mappings
  terms : Mappings
  vocab : Option IRI
  resolve : IRI → Str → IRI

/-- RDFa Core §7.4.3 term syntax (`NCNameStartChar termChar*`), approximated: non-empty, no
colon, no white space, no `/` or `#`, not starting with a digit, `-` or `.`. -/
def isTermSyntax (s : Str) : Bool :=
  match s with
  | c :: _ => !(isDigitC c || c == '-' || c == '.') &&
      !s.any (fun d => d == ':' || isWS d || d == '/' || d == '#')
  | [] => false

/-- RDFa Core §6/§7.4: a CURIE `prefix:reference`: `_:x` is a blank node, the empty prefix is
the default prefix mapping `http://www.w3.org/1999/xhtml/vocab#`, other prefixes are looked
up (case-insensitively: "the value to be mapped MUST be converted to lower case"). `none`: not
a CURIE with a defined prefix. -/
def curie (sc : Scope) (s : Str) : Option Resource :=
  match splitColon s with
  | some (p, r) =>
    if p == hs% "_" then some (.bnode (.named r))
    else if p.isEmpty then some (.iri (xhvNS ++ r))
    else match lookupM sc.mappings (lower p) with
      | some ns => some (.iri (ns ++ r))
      | none => none
  | none => none

/-- RDFa Core §7.4.3, `TERMorCURIEorAbsIRI`: a term (local default vocabulary first, then the
term mappings, exact then case-insensitive), else a CURIE, else an absolute IRI; otherwise the
value is ignored (`none`). -/
def evalTermOrCurieOrAbsIRI (sc : Scope) (s : Str) : Option Resource :=
  if isTermSyntax s then
    match sc.vocab with
    | some v => some (.iri (v ++ s))
    | none =>
      match lookupM sc.terms s with
      | some i => some (.iri i)
      | none =>
        match sc.terms.find? (fun p => lower p.1 == lower s) with
        | some p => some (.iri p.2)
        | none => none
  else match curie sc s with
    | some r => some r
    | none => if isAbsIRI s then some (.iri s) else none

/-- The IRIs of a `TERMorCURIEorAbsIRIs` value (blank nodes are dropped: the stand-in has IRI
predicates and types only where an IRI is required). -/
def evalIRIs (sc : Scope) (v : Str) : List IRI :=
  (tokens v).filterMap (fun t => match evalTermOrCurieOrAbsIRI sc t with
    | some (.iri i) => some i
    | _ => none)

/-- RDFa Core §7.4, `SafeCURIEorCURIEorIRI` (`@about`, `@resource`): a safe CURIE `[...]` (ignored
when its prefix is undefined), else a CURIE with a defined prefix, else an IRI resolved against
the base. -/
def evalSafeCurieOrCurieOrIRI (sc : Scope) (s : Str) : Option Resource :=
  match s with
  | '[' :: rest =>
    if rest.getLast? == some ']' then curie sc rest.dropLast
    else some (.iri (sc.resolve sc.base s))
  | _ =>
    match curie sc s with
    | some r => some r
    | none => some (.iri (sc.resolve sc.base s))

/-- RDFa Core §7.4, `IRI` (`@href`, `@src`): resolved against the base. -/
def evalIRI (sc : Scope) (s : Str) : Resource := .iri (sc.resolve sc.base s)

/-- RDFa Core §5 `@prefix`: a white-space separated list of `NCName ':'` and IRI pairs; a
malformed token is skipped. -/
def parsePrefixAux : Option Str → List Str → Mappings
  | _, [] => []
  | some p, t :: rest => (p, t) :: parsePrefixAux none rest
  | none, t :: rest =>
    if t.getLast? == some ':' && t.length ≥ 2 then parsePrefixAux (some t.dropLast) rest
    else parsePrefixAux none rest

def parsePrefix (v : Str) : Mappings := parsePrefixAux none (tokens v)

/-! ## Processor graph (RDFa Core §7.6; HTML+RDFa §3.1 item 6) -/

/-- The message classes the stand-in emits. `prefixRedefinition` is the class HTML+RDFa §3.1
item 6 names (`rdfa:PrefixRedefinition`); `documentError` is RDFa Core's `rdfa:DocumentError`. -/
inductive MsgClass where
  | prefixRedefinition
  | documentError
  deriving DecidableEq, Repr

structure Msg where
  cls : MsgClass
  text : Str
  deriving DecidableEq, Repr

def MsgClass.iri : MsgClass → IRI
  | .prefixRedefinition => rdfaNS ++ hs% "PrefixRedefinition"
  | .documentError => rdfaNS ++ hs% "DocumentError"

/-- RDFa Core §7.6.1: each message is a resource typed with its class, with a `dc:description`
(the `dc:date` time stamp is a parameter of the environment and not generated). The message
nodes are named `_:pg<n>`. -/
def msgTriples (ms : List Msg) : Graph :=
  (List.range ms.length).zip ms |>.flatMap (fun (i, m) =>
    let b : Resource := .bnode (.named (hs% "pg" ++ (toString i).toList))
    [⟨b, rdfType, .res (.iri m.cls.iri)⟩,
     ⟨b, hs% "http://purl.org/dc/terms/description", .lit (.plain m.text none)⟩])

/-! ## Host rules

The host language fixes the initial context and the language and base rules (RDFa Core §4.2),
and HTML+RDFa §3.1 adds the numbered extensions, each a switch here. -/

structure Rules where
  /-- Initial context: IRI mappings (prefixes), applied in order. -/
  initPrefixes : Mappings
  /-- Initial context: term mappings. -/
  initTerms : Mappings
  /-- "The default vocabulary URI is undefined" (§3.1 item 1) or a host default. -/
  defaultVocab : Option IRI
  /-- IRI resolution (RFC 3986; parameter). -/
  resolve : IRI → Str → IRI
  /-- The language after entering an element (§3.1 item 4, §3.3). -/
  langOf : Option Str → Attrs → Option Str := enterLanguage
  /-- Mappings declared by `@xmlns:` on an element (RDFa Core §7.5 step 3, "SHOULD also permit";
  HTML+RDFa §5.1). -/
  xmlnsMappings : Attrs → Mappings
  /-- Whether `@xml:base` sets the base (§3.1 item 3, XHTML5 only). -/
  xmlBase : Bool := false
  /-- §3.1 item 6: `rdfa:PrefixRedefinition` warnings. -/
  prefixRedefinitionWarning : Bool := false
  /-- §3.1 item 7: non-CURIE `@rel`/`@rev` values ignored when `@property` is present. -/
  relRevFilter : Bool := false
  /-- §3.1 item 8 (and XHTML+RDFa §3): `head`/`body` take the parent object as subject. -/
  headBody : Bool := false
  /-- §3.1 item 9: `@datetime`. -/
  datetime : Bool := false
  /-- §3.1 item 10: the `time` element. -/
  timeElement : Bool := false
  /-- §3.1 item 11: `rdf:HTML` literals. -/
  htmlLiteral : Bool := false
  /-- Whether a skipped element passes its local default vocabulary on (RDFa Core §7.5 step 13
  read literally: it does not; see the Observations). -/
  skipPassesVocab : Bool := true
  /-- Serialisation of an XML literal (§3.4): the active IRI mappings, the default namespace,
  the child nodes; `none` when an error occurs ("the triple containing the XMLLiteral MUST NOT
  be generated"). -/
  serializeXml : Mappings → Option IRI → List Node → Option Str
  /-- Serialisation of an HTML literal (§3.1 item 11, "serializing all child nodes to text"). -/
  serializeHtml : List Node → Str

/-! ## Evaluation context and processor state (RDFa Core §7.2, stand-in) -/

/-- RDFa Core §7.2 evaluation context (without the list mapping). An incomplete triple is a
predicate with a direction (`true` = forward). `defaultNs` is the in-scope `@xmlns` default
namespace, needed for XML literals (HTML+RDFa §3.4). -/
structure Ctx where
  base : IRI
  parentSubject : Resource
  parentObject : Option Resource
  mappings : Mappings
  incomplete : List (Bool × IRI)
  lang : Option Str
  terms : Mappings
  vocab : Option IRI
  defaultNs : Option IRI

structure St where
  next : Nat := 0
  out : List Triple := []
  pg : List Msg := []

def St.emit (st : St) (t : Triple) : St := { st with out := st.out ++ [t] }
def St.warn (st : St) (c : MsgClass) (s : Str) : St := { st with pg := st.pg ++ [⟨c, s⟩] }
def St.fresh (st : St) : Resource × St := (.bnode (.gen st.next), { st with next := st.next + 1 })

/-- First of two options. -/
def orElse {α : Type} : Option α → Option α → Option α
  | some a, _ => some a
  | none, b => b

/-- HTML+RDFa §3.1 item 8: "first check to see if the element is the head or body element". -/
def isHeadOrBody (name : Str) : Bool := name == hs% "head" || name == hs% "body"

/-- HTML+RDFa §3.1 item 7: "if the @property attribute and the @rel and/or @rev attribute
exists on the same element, the non-CURIE and non-URI @rel and @rev values are ignored. If,
after this, the value of @rel and/or @rev becomes empty, then the processor MUST act as if the
respective attribute is not present." A value is a CURIE or an IRI exactly when it contains a
colon (terms cannot). Returns the tokens of the attribute if it is (still) present. -/
def relRevTokens (r : Rules) (hasProperty : Bool) (v : Option Str) : Option (List Str) :=
  match v with
  | none => none
  | some s =>
    if r.relRevFilter && hasProperty then
      let ts := (tokens s).filter (fun t => (splitColon t).isSome)
      if ts.isEmpty then none else some ts
    else some (tokens s)

/-- HTML+RDFa §3.1 items 9 and 10: the `@datetime` value used for the current property value:
present only "unless @content is also present"; for a `time` element without `@datetime` or
`@content`, "act as if there is a @datetime attribute containing exactly the element's text
value". -/
def datetimeOf (r : Rules) (name : Str) (as : Attrs) (cs : List Node) : Option Str :=
  if r.datetime && !(as.has (hs% "content")) then
    match as.get? (hs% "datetime") with
    | some d => some d
    | none => if r.timeElement && name == hs% "time" then some (Node.textContentList cs) else none
  else none

/-- HTML+RDFa §3.1 item 9: "if the value of @datetime lexically matches a valid xsd:date,
xsd:time, xsd:dateTime, xsd:duration, xsd:gYear, or xsd:gYearMonth a typed literal must be
generated, with its datatype set to the matching xsd datatype", tested in the suggested order
"xsd:duration, xsd:dateTime, xsd:date, xsd:time, xsd:gYearMonth, and xsd:gYear". -/
def datetimeDatatype (l : Str) : Option IRI :=
  if isDuration l then some (xsdName (hs% "duration"))
  else if isDateTime l then some (xsdName (hs% "dateTime"))
  else if isDate l then some (xsdName (hs% "date"))
  else if isTime l then some (xsdName (hs% "time"))
  else if isGYearMonth l then some (xsdName (hs% "gYearMonth"))
  else if isGYear l then some (xsdName (hs% "gYear"))
  else none

/-- RDFa Core §7.5 step 11 with HTML+RDFa §3.1 items 9-11: the current property value.
`none`: no value (the XML literal could not be produced, §3.4). -/
def propertyValue (r : Rules) (sc : Scope) (lang : Option Str) (defaultNs : Option IRI)
    (name : Str) (as : Attrs) (cs : List Node) (relOrRev : Bool)
    (aboutPresent : Bool) (typed : Option Resource) : Option Term :=
  let content := as.get? (hs% "content")
  let dtime := datetimeOf r name as cs
  let text := Node.textContentList cs
  -- the lexical value of sub-steps 1 and 2: @content, else (item 9) @datetime, else the text
  let lex := match content with | some c => c | none => match dtime with | some d => d | none => text
  match as.get? (hs% "datatype") with
  | some dv =>
    match evalTermOrCurieOrAbsIRI sc (trim dv) with
    | some (.iri d) =>
      if d == rdfXMLLiteral then
        -- sub-step 3, XML literal (HTML+RDFa §3.4)
        (r.serializeXml sc.mappings defaultNs cs).map (fun s => .lit (.typed s rdfXMLLiteral))
      else if r.htmlLiteral && d == rdfHTML then
        -- item 11, HTML literal ("immediately after sub-step 2"; see Observations)
        some (.lit (.typed (r.serializeHtml cs) rdfHTML))
      else
        -- sub-step 1, typed literal
        some (.lit (.typed lex d))
    | _ =>
      -- sub-step 2, "@datatype is present but has an empty value"
      some (.lit (.plain lex none))
  | none =>
    match content with
    | some c => some (.lit (.plain c lang))
    | none =>
      match dtime with
      | some d =>
        match datetimeDatatype d with
        | some t => some (.lit (.typed d t))
        | none => some (.lit (.plain d lang))
      | none =>
        let resAttr : Option Resource :=
          if relOrRev then none
          else orElse ((as.get? (hs% "resource")).bind (evalSafeCurieOrCurieOrIRI sc))
                (orElse ((as.get? (hs% "href")).map (evalIRI sc)) ((as.get? (hs% "src")).map (evalIRI sc)))
        match resAttr with
        | some x => some (.res x)
        | none =>
          match (if as.has (hs% "typeof") && !aboutPresent then typed else none) with
          | some t => some (.res t)
          | none => some (.lit (.plain text lang))

/-- One element of the Sequence, steps 1-12 (RDFa Core §7.5), with the HTML+RDFa §3.1
extensions; returns the new state and the evaluation context for the children (step 13). -/
def elementStep (r : Rules) (isRoot : Bool) (ctx : Ctx) (st : St)
    (name : Str) (as : Attrs) (cs : List Node) : St × Ctx :=
  -- §3.1 item 3 (XHTML5): @xml:base
  let base := if r.xmlBase then
      (match as.get? (hs% "xml:base") with | some b => r.resolve ctx.base b | none => ctx.base)
    else ctx.base
  -- step 2: @vocab
  let (vocab, st) := match as.get? (hs% "vocab") with
    | some v =>
      let v := trim v
      if v.isEmpty then (r.defaultVocab, st)
      else
        let vi := r.resolve base v
        (some vi, st.emit ⟨.iri base, rdfaUsesVocabulary, .res (.iri vi)⟩)
    | none => (ctx.vocab, st)
  -- step 3: @xmlns: (first) and @prefix; §3.1 item 6: rdfa:PrefixRedefinition
  let decls := r.xmlnsMappings as ++ (match as.get? (hs% "prefix") with | some v => parsePrefix v | none => [])
  let (mappings, st) := decls.foldl (fun (acc : Mappings × St) (kv : Str × IRI) =>
      let k := lower kv.1
      let st' := if r.prefixRedefinitionWarning then
          (match lookupM acc.1 k with
           | some old => if old != kv.2 then acc.2.warn .prefixRedefinition (hs% "prefix redefined: " ++ k) else acc.2
           | none => acc.2)
        else acc.2
      (setM acc.1 k kv.2, st')) (ctx.mappings, st)
  let defaultNs := match as.get? (hs% "xmlns") with | some v => some v | none => ctx.defaultNs
  -- step 4: language
  let lang := r.langOf ctx.lang as
  -- §3.1 item 7, immediately after step 4
  let hasProp := as.has (hs% "property")
  let relT := relRevTokens r hasProp (as.get? (hs% "rel"))
  let revT := relRevTokens r hasProp (as.get? (hs% "rev"))
  let sc : Scope := { base, mappings, terms := ctx.terms, vocab, resolve := r.resolve }
  let about := (as.get? (hs% "about")).bind (evalSafeCurieOrCurieOrIRI sc)
  let resource := (as.get? (hs% "resource")).bind (evalSafeCurieOrCurieOrIRI sc)
  let href := (as.get? (hs% "href")).map (evalIRI sc)
  let src := (as.get? (hs% "src")).map (evalIRI sc)
  let hasTypeof := as.has (hs% "typeof")
  let rootSubj : Option Resource := if isRoot then evalSafeCurieOrCurieOrIRI sc [] else none
  let headBodySubj : Option Resource := if r.headBody && isHeadOrBody name then ctx.parentObject else none
  -- steps 5 and 6: new subject, current object resource, typed resource
  let (newSubject, currentObject, typed, skip, st) :
      Option Resource × Option Resource × Option Resource × Bool × St :=
    if relT.isNone && revT.isNone then
      if hasProp && !(as.has (hs% "content")) && !(as.has (hs% "datatype")) then
        -- step 5, first alternative
        let ns := orElse about (orElse headBodySubj (orElse rootSubj ctx.parentObject))
        if hasTypeof then
          let (t, st) := match orElse about (orElse rootSubj (orElse resource (orElse href src))) with
            | some t => (t, st)
            | none => st.fresh
          (ns, some t, some t, false, st)
        else (ns, none, none, false, st)
      else
        -- step 5, second alternative
        match orElse about (orElse resource (orElse href src)) with
        | some s => (some s, none, if hasTypeof then some s else none, false, st)
        | none =>
          match orElse headBodySubj rootSubj with
          | some s => (some s, none, if hasTypeof then some s else none, false, st)
          | none =>
            if hasTypeof then
              let (b, st) := st.fresh
              (some b, none, some b, false, st)
            else (ctx.parentObject, none, none, !hasProp, st)
    else
      -- step 6
      let ns := orElse about (orElse headBodySubj (orElse rootSubj ctx.parentObject))
      let typedA := if hasTypeof then about else none
      match orElse resource (orElse href src) with
      | some o => (ns, some o, orElse typedA (if hasTypeof && about.isNone then some o else none), false, st)
      | none =>
        if hasTypeof && about.isNone then
          let (b, st) := st.fresh
          (ns, some b, some b, false, st)
        else (ns, none, typedA, false, st)
  -- step 7: types
  let st := match typed with
    | some t => (evalIRIs sc ((as.get? (hs% "typeof")).getD [])).foldl
        (fun st ty => st.emit ⟨t, rdfType, .res (.iri ty)⟩) st
    | none => st
  let relP := match relT with | some ts => ts.filterMap (fun t => match evalTermOrCurieOrAbsIRI sc t with | some (.iri i) => some i | _ => none) | none => []
  let revP := match revT with | some ts => ts.filterMap (fun t => match evalTermOrCurieOrAbsIRI sc t with | some (.iri i) => some i | _ => none) | none => []
  -- steps 9 and 10
  let (currentObject, localIncomplete, st) :
      Option Resource × List (Bool × IRI) × St :=
    match currentObject, newSubject with
    | some o, some s =>
      let st := relP.foldl (fun st p => st.emit ⟨s, p, .res o⟩) st
      let st := revP.foldl (fun st p => st.emit ⟨o, p, .res s⟩) st
      (some o, [], st)
    | some o, none => (some o, [], st)
    | none, _ =>
      -- "but there are predicates present": at least one evaluated predicate
      if !relP.isEmpty || !revP.isEmpty then
        let (b, st) := st.fresh
        (some b, relP.map (fun p => (true, p)) ++ revP.map (fun p => (false, p)), st)
      else (none, [], st)
  -- step 11: current property value
  let st := match as.get? (hs% "property"), newSubject with
    | some pv, some s =>
      match propertyValue r sc lang defaultNs name as cs (relT.isSome || revT.isSome) about.isSome typed with
      | some v => (evalIRIs sc pv).foldl (fun st p => st.emit ⟨s, p, v⟩) st
      | none => st
    | _, _ => st
  -- step 12: complete the incomplete triples of the evaluation context
  let st := match skip, newSubject with
    | false, some s =>
      ctx.incomplete.foldl (fun st (fp : Bool × IRI) =>
        if fp.1 then st.emit ⟨ctx.parentSubject, fp.2, .res s⟩
        else st.emit ⟨s, fp.2, .res ctx.parentSubject⟩) st
    | _, _ => st
  -- step 13: the evaluation context for the children
  let child : Ctx :=
    if skip then
      { ctx with base, mappings, lang, defaultNs, vocab := if r.skipPassesVocab then vocab else ctx.vocab }
    else
      { base, mappings, lang, defaultNs, vocab, terms := ctx.terms,
        parentSubject := match newSubject with | some s => s | none => ctx.parentSubject,
        parentObject := some (match orElse currentObject newSubject with | some o => o | none => ctx.parentSubject),
        incomplete := localIncomplete }
  (st, child)

mutual
/-- RDFa Core §7.5: "All elements in the tree are also processed according to the rules
described below, depth-first". Text nodes carry no attributes. -/
def procNode (r : Rules) (isRoot : Bool) (ctx : Ctx) (st : St) : Node → St
  | .text _ => st
  | .element name as cs =>
    let (st', ctx') := elementStep r isRoot ctx st name as cs
    procList r ctx' st' cs

def procList (r : Rules) (ctx : Ctx) (st : St) : List Node → St
  | [] => st
  | n :: ns => procList r ctx (procNode r false ctx st n) ns
end

/-- RDFa Core §7.5, the initial evaluation context: "the base is set to the IRI of the document
(or another value specified in a language specific manner such as the HTML base element); the
parent subject is set to the base value; the parent object is set to null; ... the list of IRI
mappings ... the term mappings ... the default vocabulary" from the host's initial context. -/
def initCtx (r : Rules) (base : IRI) (lang : Option Str) : Ctx :=
  { base, parentSubject := .iri base, parentObject := none, mappings := r.initPrefixes,
    incomplete := [], lang, terms := r.initTerms, vocab := r.defaultVocab, defaultNs := none }

/-- The output of the Sequence: the output graph and the processor-graph messages. Processing
starts at the root element (the document element), marked as the root. -/
structure Output where
  graph : Graph
  messages : List Msg

def runSequence (r : Rules) (base : IRI) (lang : Option Str) (root : Node) : Output :=
  let st := procNode r true (initCtx r base lang) {} root
  { graph := dedupT st.out, messages := st.pg }

end Owl2Verify.SemWeb.Full.HtmlRdfa
