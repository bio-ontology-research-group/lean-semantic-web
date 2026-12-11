import Owl2Verify.SemWeb.Full.RifBldCore.Syntax

/-!
# RIF-BLD (Second Edition)
## Part 4: XML serialization (Section 4), the mapping χ[bld] (Section 4.3)

XML documents are modelled as element trees (`XNode`); `render` prints them without white space
(the spec's tables use white space only for layout). Validity with respect to the normative XML
Schema (Appendix 9) is a parameter of `AdmissibleXML`; the schema itself is transcribed in
`XmlSchema.lean` (`XmlSchema.ValidBLD`, `XmlSchema.AdmissibleBLD`). Character escaping of
text content is not modelled. Base and Prefix directives are not mapped ("these directives should
be handled by expanding the associated shortcuts"); all constants are already in full form.
-/

namespace Owl2Verify.SemWeb.Full.RifBldCore

/-- An XML element or a text node. -/
inductive XNode where
  | elem (tag : String) (attrs : List (String × String)) (kids : List XNode)
  | text (s : String)

mutual
/-- Serialise an XML tree (no white space, no escaping). -/
def XNode.render : XNode → String
  | .text s => s
  | .elem t as ks =>
      "<" ++ t ++ String.join (as.map fun p => " " ++ p.1 ++ "=\"" ++ p.2 ++ "\"") ++ ">" ++
        XNode.renderL ks ++ "</" ++ t ++ ">"
/-- Serialise a list of XML trees. -/
def XNode.renderL : List XNode → String
  | [] => ""
  | k :: ks => XNode.render k ++ XNode.renderL ks
end

mutual
/-- Structural equality of XML trees (attributes compared as lists). -/
def XNode.beq : XNode → XNode → Bool
  | .text a, .text b => a == b
  | .elem t as ks, .elem u bs ls => t == u && as == bs && XNode.beqL ks ls
  | _, _ => false
/-- List version of `XNode.beq`. -/
def XNode.beqL : List XNode → List XNode → Bool
  | [], [] => true
  | a :: as, b :: bs => XNode.beq a b && XNode.beqL as bs
  | _, _ => false
end

/-- An element without attributes. -/
def el (t : String) (ks : List XNode) : XNode := .elem t [] ks
/-- An element with `ordered="yes"`. -/
def elo (t : String) (ks : List XNode) : XNode := .elem t [("ordered", "yes")] ks

/-- §4.3.3: the annotation's `<id>` and `<meta>` become the first children of the element of the
annotated construct ("The id and meta elements ... can occur optionally as the initial children
of any Class element"). -/
def XNode.prepend (pre : List XNode) : XNode → XNode
  | .elem t as ks => .elem t as (pre ++ ks)
  | n => n

/-- §4.3.1 "The function remove-outer-quotes used in the translation removes enclosing double
quotes from a string and leaves unquoted strings untouched." -/
def removeOuterQuotes (s : String) : String :=
  match s.toList with
  | '"' :: rest => match rest.reverse with
      | '"' :: mid => String.ofList mid.reverse
      | _ => s
  | _ => s

/-- §4.3.1 row `"unicodestring"^^symspace` ↦ `<Const type="symspace">unicodestring</Const>`. -/
def chiConst (c : Const) : XNode := .elem "Const" [("type", c.sym)] [.text c.lex]

mutual
/-- §4.3.1–4.3.3 the mapping χ[bld]. The flag `pred` distinguishes "the positional and
named-argument terms that occur in the context of atomic formulas", written `pred(...)` in the
tables and mapped to `<Atom>`, from "the terms that occur as individuals", written `func(...)`
and mapped to `<Expr>`. Rows:
* `And(...)` ↦ `<And><formula>..</formula>...</And>`; `Or` likewise;
* `Exists variable[1] ... (premise)` ↦ `<Exists><declare>..</declare>...<formula>..</formula>`;
* `External(atomexpr)` ↦ `<External><content>..</content></External>`;
* `pred()` ↦ `<Atom><op>..</op></Atom>`; `pred(argument[1] ...)` ↦ `... <args ordered="yes">`;
  `func(...)` likewise with `<Expr>`;
* `List(...)` ↦ `<List><items ordered="yes">..</items></List>`, with `<rest>` for `| remainder`;
* `pred(name[1] -> filler[1] ...)` ↦ `<Atom><op>..</op><slot ordered="yes"><Name>..</Name>..`;
* `inst[key -> filler ...]` ↦ `<Frame><object>..</object><slot ordered="yes">.. ..</slot>`;
* `inst # class` ↦ `<Member><instance>..</instance><class>..</class></Member>`;
* `sub ## super` ↦ `<Subclass><sub>..</sub><super>..</super></Subclass>`;
* `left = right` ↦ `<Equal><left>..</left><right>..</right></Equal>`;
* `"unicodestring"^^symspace` ↦ `<Const type="symspace">unicodestring</Const>`;
* `?name` ↦ `<Var>name</Var>`;
* §4.3.2 `Group(...)` ↦ `<Group><sentence>..</sentence>...</Group>`,
  `Forall ... (rule)` ↦ `<Forall><declare>..</declare>...<formula>..</formula></Forall>`,
  `conclusion :- condition` ↦ `<Implies><if>..</if><then>..</then></Implies>`;
* §4.3.3 annotations: `(* iriconst? frameconj? *) X` ↦ X's element with `<id>` and `<meta>`
  first. -/
def chi (pred : Bool) : Expr → XNode
  | .const c => chiConst c
  | .var v => el "Var" [.text (removeOuterQuotes v)]
  | .pos f [] => el (if pred then "Atom" else "Expr") [el "op" [chiConst f]]
  | .pos f as => el (if pred then "Atom" else "Expr")
      [el "op" [chiConst f], elo "args" (chiL false as)]
  | .named f ns vs => el (if pred then "Atom" else "Expr")
      (el "op" [chiConst f] ::
      List.zipWith (fun n v => elo "slot" [el "Name" [.text (removeOuterQuotes n)], v]) ns
        (chiL false vs))
  | .list as => el "List" [elo "items" (chiL false as)]
  | .openList as t => el "List" [elo "items" (chiL false as), el "rest" [chi false t]]
  | .equal a b => el "Equal" [el "left" [chi false a], el "right" [chi false b]]
  | .member a b => el "Member" [el "instance" [chi false a], el "class" [chi false b]]
  | .subclass a b => el "Subclass" [el "sub" [chi false a], el "super" [chi false b]]
  | .frame o ks vs => el "Frame" (el "object" [chi false o] ::
      List.zipWith (fun k v => elo "slot" [k, v]) (chiL false ks) (chiL false vs))
  | .external t => el "External" [el "content" [chi pred t]]
  | .and fs => el "And" (chiWrap "formula" true fs)
  | .or fs => el "Or" (chiWrap "formula" true fs)
  | .exists vs f => el "Exists" (vs.map (fun v => el "declare" [el "Var" [.text v]]) ++
      [el "formula" [chi true f]])
  | .implies c b => el "Implies" [el "if" [chi true b], el "then" [chi true c]]
  | .forall vs f => el "Forall" (vs.map (fun v => el "declare" [el "Var" [.text v]]) ++
      [el "formula" [chi true f]])
  | .group fs => el "Group" (chiWrap "sentence" true fs)
  | .annot i none e => (chi pred e).prepend
      ((i.map (fun c => [el "id" [.elem "Const" [("type", c.sym)] [.text c.lex]]])).getD [])
  | .annot i (some m) e => (chi pred e).prepend
      ((i.map (fun c => [el "id" [.elem "Const" [("type", c.sym)] [.text c.lex]]])).getD [] ++
        [el "meta" [chi true m]])
/-- Map a list. -/
def chiL (pred : Bool) : List Expr → List XNode
  | [] => []
  | e :: es => chi pred e :: chiL pred es
/-- Map a list, wrapping each image in a role element. -/
def chiWrap (role : String) (pred : Bool) : List Expr → List XNode
  | [] => []
  | e :: es => el role [chi pred e] :: chiWrap role pred es
end

/-- §4.3.2 the document row: `Document(Import(loc[1] prfl[1]?) ... group?)` ↦
`<Document><directive><Import><location>..</location><profile>..</profile>?</Import>
</directive>...<payload>..</payload>?</Document>`. -/
def chiDoc (d : Document) : XNode :=
  let dirs := d.directives.filterMap fun
    | .imp i m l p => some (el "directive" [(el "Import"
        ([el "location" [.text l]] ++ ((p.map fun q => [el "profile" [.text q]]).getD []))).prepend
        ((i.map (fun c => [el "id" [.elem "Const" [("type", c.sym)] [.text c.lex]]])).getD [] ++
          ((m.map fun m => [el "meta" [chi true m]]).getD []))])
    | _ => none
  let pay := (d.group.map fun g => [el "payload" [chi true g]]).getD []
  (el "Document" (dirs ++ pay)).prepend
    ((d.annId.map (fun c => [el "id" [.elem "Const" [("type", c.sym)] [.text c.lex]]])).getD [] ++
      ((d.annMeta.map fun m => [el "meta" [chi true m]]).getD []))

/-- §4 Definition (Valid BLD document in XML syntax): "an XML document that is valid with
respect to the XML schema in Appendix XML Schema for BLD". `schemaValid` is a parameter here;
`XmlSchema.ValidBLD` instantiates it with the transcribed schema. -/
def ValidXML (schemaValid : XNode → Prop) (x : XNode) : Prop := schemaValid x

/-- §4 Definition (Admissible BLD document in XML syntax): "a valid BLD document in XML syntax
that is the image of a well-formed RIF-BLD document in the presentation syntax ... under the
presentation-to-XML syntax mapping χ[bld]". -/
def AdmissibleXML (schemaValid : XNode → Prop) (r : Reading) (L : Lang) (x : XNode) : Prop :=
  ValidXML schemaValid x ∧ ∃ Δ, WFDocument r L Δ ∧ chiDoc Δ = x

end Owl2Verify.SemWeb.Full.RifBldCore
