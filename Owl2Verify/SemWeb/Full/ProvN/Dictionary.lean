import Owl2Verify.SemWeb.Full.ProvN.Examples1

/-!
  Owl2Verify.SemWeb.Full.ProvN.Dictionary

  PROV-Dictionary: Modeling Provenance for Dictionary Data Structures, W3C Working Group Note
  30 April 2013 (https://www.w3.org/TR/2013/NOTE-prov-dictionary-20130430/): §3 conceptual
  definitions, §4 PROV-N notation (productions [1]-[8]), §7 inferences D1-D8, constraints
  D9-D12 and typing D13, Examples 1-9 and part of Appendix A.  §5 (PROV-O) and §6 (PROV-XML)
  are not translated (see the coverage file).
-/

namespace Owl2Verify.SemWeb.Full.ProvN.Dictionary

open Owl2Verify.SemWeb.Full.ProvN

/-! ## §3 Conceptual definitions -/

/-- §3 "prov:Dictionary is a subtype of prov:Collection"; "prov:EmptyDictionary is a subtype of
both prov:EmptyCollection and prov:Dictionary". -/
def subtypeOf : List (String × String) :=
  [("Dictionary", "Collection"), ("EmptyDictionary", "EmptyCollection"),
   ("EmptyDictionary", "Dictionary")]

/-- A key: §3.1 "key_1 is a value". -/
abbrev Key := Value

/-- §3.1 "A dictionary membership relation, written prov:hadDictionaryMember(d, e_1, key_1),
has: dictionary (d); entity (e_1); key (key_1)". -/
structure Membership where
  dictionary : QName
  entity : QName
  key : Key
deriving DecidableEq, Repr

/-- §3.2 "An Insertion relation, written prov:derivedByInsertionFrom(id; d2, d1, {(key_1, e_1),
..., (key_n, e_n)}, attrs), has: id (OPTIONAL); after (d2); before (d1); key-entity-set;
attributes (OPTIONAL)". -/
structure Insertion where
  id : Option QName
  after : QName
  before : QName
  keyEntitySet : List (Key × QName)
  attrs : Attrs
deriving DecidableEq, Repr

/-- §3.3 "A Removal relation, written prov:derivedByRemovalFrom(id; d2, d1, {key_1, ...
key_n}, attrs), has: id (OPTIONAL); after (d2); before (d1); key-set; attributes (OPTIONAL)". -/
structure Removal where
  id : Option QName
  after : QName
  before : QName
  keySet : List Key
  attrs : Attrs
deriving DecidableEq, Repr

/-- The dictionary statements, plus the PROV statements they interact with. -/
inductive DStmt where
  | member (m : Membership)
  | insertion (i : Insertion)
  | removal (r : Removal)
  | prov (s : Stmt)
deriving DecidableEq, Repr

/-! ## §4 PROV-N notation -/

/-- [5] key ::= literal -/
def key : P Literal := literal

/-- [7] keyEntityPair ::= "(" key "," eIdentifier ")" -/
def keyEntityPair : P (Literal × QName) := do
  tok "("; let k ← key; tok ","; let e ← qname; tok ")"; pure (k, e)

/-- [6] keyEntityPairs ::= keyEntityPair ("," keyEntityPair)* -/
def keyEntityPairs (L : Nat) : P (List (Literal × QName)) := do
  let p ← keyEntityPair
  let ps ← manyF (tok "," *> keyEntityPair) L
  pure (p :: ps)

/-- [8] keySet ::= key ("," key)* -/
def keySet (L : Nat) : P (List Literal) := do
  let k ← key
  let ks ← manyF (tok "," *> key) L
  pure (k :: ks)

/-- The name token `prov:xxx` of the dictionary productions (a qualified name, so a keyword
check against the next character as for the PROV-N keywords). -/
def provName (n : String) : P Unit := kw ("prov:" ++ n)

/-- How the optional identifier is read: `literal` follows the productions as printed,
`(optionalIdentifier ";")?`, which with [10] optionalIdentifier ::= ( identifierOrMarker ";" )?
asks for two semicolons; `repaired` reads it as [10] optionalIdentifier alone (as in PROV-N
[9]-[22] and in Examples 8 and 9).  See Observations. -/
inductive IdReading where
  | literal | repaired
deriving DecidableEq, Repr

/-- The optional identifier part under a reading. -/
def idPart : IdReading → P OptionalIdentifier
  | .literal => do
      let r ← optional (do let o ← optionalIdentifier; tok ";"; pure o)
      pure (r.bind id)
  | .repaired => optionalIdentifier

/-- [1] dictionaryMembershipExpression ::= "prov:hadDictionaryMember" "(" dIdentifier ","
eIdentifier "," key ")"  ([4] dIdentifier ::= identifier) -/
def dictionaryMembershipExpression : P DStmt := do
  provName "hadDictionaryMember"; tok "("
  let d ← qname; tok ","; let e ← qname; tok ","; let k ← key; tok ")"
  pure (.member ⟨d, e, k.toValue⟩)

/-- [2] derivationByInsertionFromExpression ::= "prov:derivedByInsertionFrom" "("
(optionalIdentifier ";")? dIdentifier "," dIdentifier "," "{" keyEntityPairs "}"
optionalAttributeValuePairs ")" -/
def derivationByInsertionFromExpression (rd : IdReading) (L : Nat) : P DStmt := do
  provName "derivedByInsertionFrom"; tok "("
  let oid ← idPart rd
  let d2 ← qname; tok ","; let d1 ← qname; tok ","
  tok "{"; let kvs ← keyEntityPairs L; tok "}"
  let a ← optionalAttributeValuePairs L
  tok ")"
  pure (.insertion ⟨optId oid, d2, d1, kvs.map (fun (k, e) => (k.toValue, e)), attrsOf a⟩)

/-- [3] derivationByRemovalFromExpression ::= "prov:derivedByRemovalFrom" "("
(optionalIdentifier ";")? dIdentifier "," dIdentifier "," "{" keySet "}"
optionalAttributeValuePairs ")" -/
def derivationByRemovalFromExpression (rd : IdReading) (L : Nat) : P DStmt := do
  provName "derivedByRemovalFrom"; tok "("
  let oid ← idPart rd
  let d2 ← qname; tok ","; let d1 ← qname; tok ","
  tok "{"; let ks ← keySet L; tok "}"
  let a ← optionalAttributeValuePairs L
  tok ")"
  pure (.removal ⟨optId oid, d2, d1, ks.map Literal.toValue, attrsOf a⟩)

/-- A dictionary expression or a PROV-N expression (with a PROV-DM statement). -/
def dexpression (rd : IdReading) (L : Nat) : P DStmt :=
  dictionaryMembershipExpression <|> derivationByInsertionFromExpression rd L
  <|> derivationByRemovalFromExpression rd L
  <|> (do let e ← expression L
          match e.toStmt with
          | some s => pure (.prov s)
          | none => failure)

/-- Parse a sequence of dictionary/PROV expressions. -/
def parseD (rd : IdReading) (s : String) : Option (List DStmt) :=
  (decodeUEscapes s.toList).bind (runAll (fun L => manyF (dexpression rd L) L))

/-! ## §4.1 types -/

/-- §4.1 "A Dictionary or an EmptyDictionary MUST be expressed as an entityExpression with
attribute prov:type='prov:Dictionary', or prov:type='prov:EmptyDictionary'".  `lenient`
also accepts the string form `prov:type="prov:EmptyDictionary"` used by Example 5. -/
def hasType (lenient : Bool) (t : String) : DStmt → Option QName
  | .prov s@(.entity id _) =>
      if s.hasProvType t ||
         (lenient && s.attrs.any (fun (k, v) => k == provQ "type" && v == ⟨"prov:" ++ t, xsdQ "string", none⟩))
      then some id else none
  | _ => none

/-! ## §7 Inferences and constraints on a finite instance -/

/-- Dictionary membership facts of an instance. -/
def members (I : List DStmt) : List Membership :=
  I.filterMap (fun s => match s with | .member m => some m | _ => none)

def insertions (I : List DStmt) : List Insertion :=
  I.filterMap (fun s => match s with | .insertion i => some i | _ => none)

def removals (I : List DStmt) : List Removal :=
  I.filterMap (fun s => match s with | .removal r => some r | _ => none)

/-- Collection memberships `hadMember(c, e)` of an instance. -/
def hadMembers (I : List DStmt) : List (QName × QName) :=
  I.filterMap (fun s => match s with | .prov (.membership c e) => some (c, e) | _ => none)

/-- Plain derivations `wasDerivedFrom(d2, d1)` of an instance (generated, used). -/
def derivations (I : List DStmt) : List (QName × QName) :=
  I.filterMap (fun s => match s with
    | .prov (.derivation _ e2 e1 _ _ _ _) => some (e2, e1) | _ => none)

/-- Dictionaries declared by type (D13 first clause). -/
def dictionaries (lenient : Bool) (I : List DStmt) : List QName :=
  I.filterMap (hasType lenient "Dictionary") ++ I.filterMap (hasType lenient "EmptyDictionary")

/-- Inference D1 (dictionary-membership-collection-membership): IF
prov:hadDictionaryMember(d, e1, k1) THEN hadMember(d, e1). -/
def D1 (I : List DStmt) : Bool :=
  (members I).all (fun m => (hadMembers I).contains (m.dictionary, m.entity))

/-- Inference D2 (collection-membership-dictionary-membership): IF hadMember(d, e) and
'prov:Dictionary' ∈ typeOf(d) THEN there exists a key k such that
prov:hadDictionaryMember(d, e, k). -/
def D2 (I : List DStmt) : Bool :=
  (hadMembers I).all (fun (d, e) => !(dictionaries false I).contains d ||
    (members I).any (fun m => m.dictionary == d && m.entity == e))

/-- Inference D3 (key-single-entity): IF prov:hadDictionaryMember(d1, e1, k1) and
prov:hadDictionaryMember(d1, e2, k1) THEN e1 = e2.  As a check on a ground instance (equality
of identifiers is syntactic here; PROV-CONSTRAINTS would unify). -/
def D3 (I : List DStmt) : Bool :=
  (members I).all (fun m => (members I).all (fun m' =>
    !(m.dictionary == m'.dictionary && m.key == m'.key) || m.entity == m'.entity))

/-- Inference D4 (membership-insertion-membership), both parts: membership is carried across an
insertion for keys not in K1 (the key-set of KV1), in both directions. -/
def D4 (I : List DStmt) : Bool :=
  (insertions I).all (fun ins =>
    let K1 := ins.keyEntitySet.map (·.1)
    (members I).all (fun m =>
      (!(m.dictionary == ins.before && !K1.contains m.key) ||
        (members I).contains ⟨ins.after, m.entity, m.key⟩) &&
      (!(m.dictionary == ins.after && !K1.contains m.key) ||
        (members I).contains ⟨ins.before, m.entity, m.key⟩)))

/-- Inference D5 (membership-removal-membership): first part for keys not in K1; second part
as printed, without the condition k ∉ K1 (see Observations). -/
def D5 (I : List DStmt) : Bool :=
  (removals I).all (fun rem =>
    (members I).all (fun m =>
      (!(m.dictionary == rem.before && !rem.keySet.contains m.key) ||
        (members I).contains ⟨rem.after, m.entity, m.key⟩) &&
      (!(m.dictionary == rem.after) || (members I).contains ⟨rem.before, m.entity, m.key⟩)))

/-- Inference D6 (insertion-membership): IF prov:derivedByInsertionFrom(d2, d1, KV1) THEN
prov:hadDictionaryMember(d2, e, k) for each (k, e) ∈ KV1. -/
def D6 (I : List DStmt) : Bool :=
  (insertions I).all (fun ins => ins.keyEntitySet.all (fun (k, e) =>
    (members I).contains ⟨ins.after, e, k⟩))

/-- Inference D7 (insertion-derivation): IF prov:derivedByInsertionFrom(d2, d1, KV1) THEN
prov:wasDerivedFrom(d2, d1). -/
def D7 (I : List DStmt) : Bool :=
  (insertions I).all (fun ins => (derivations I).contains (ins.after, ins.before))

/-- Inference D8 (removal-derivation). -/
def D8 (I : List DStmt) : Bool :=
  (removals I).all (fun r => (derivations I).contains (r.after, r.before))

/-- Constraint D9 (impossible-removal-membership): IF prov:derivedByRemovalFrom(d2, d1, K1) and
prov:hadDictionaryMember(d2, e, k) and k ∈ K1 THEN INVALID.  `true` = not violated. -/
def D9 (I : List DStmt) : Bool :=
  (removals I).all (fun r => (members I).all (fun m =>
    !(m.dictionary == r.after && r.keySet.contains m.key)))

/-- Constraint D10 (impossible-removal-insertion): a dictionary derived both by a removal and by
an insertion is invalid. -/
def D10 (I : List DStmt) : Bool :=
  (removals I).all (fun r => (insertions I).all (fun i => r.after != i.after))

/-- Set equality of key-entity sets (§7.1: "hold exactly the same keys, with each key ... mapped
to exactly the same entity ... regardless of ordering"). -/
def setEq {α : Type} [BEq α] (a b : List α) : Bool := a.all b.contains && b.all a.contains

/-- Constraint D11 (unique-insertion): IF prov:derivedByInsertionFrom(d2, d0, KV0) and
prov:derivedByInsertionFrom(d2, d1, KV1) THEN d0 = d1 and KV1 = KV2 (read KV0 = KV1). -/
def D11 (I : List DStmt) : Bool :=
  (insertions I).all (fun i => (insertions I).all (fun j =>
    i.after != j.after || (i.before == j.before && setEq i.keyEntitySet j.keyEntitySet)))

/-- Constraint D12 (unique-removal): ... THEN d0 = d1 and K1 = K2 (read K0 = K1). -/
def D12 (I : List DStmt) : Bool :=
  (removals I).all (fun i => (removals I).all (fun j =>
    i.after != j.after || (i.before == j.before && setEq i.keySet j.keySet)))

/-- The type facts implied by Constraint D13 (typing), as a list of (identifier, type) pairs. -/
def D13types (lenient : Bool) (I : List DStmt) : List (QName × String) :=
  (I.filterMap (hasType lenient "Dictionary")).flatMap
      (fun d => [(d, "Dictionary"), (d, "Collection"), (d, "entity")]) ++
  (I.filterMap (hasType lenient "EmptyDictionary")).flatMap
      (fun d => [(d, "EmptyDictionary"), (d, "Dictionary"), (d, "Collection"),
                 (d, "EmptyCollection"), (d, "entity")]) ++
  (members I).flatMap (fun m => [(m.dictionary, "Dictionary"), (m.dictionary, "Collection"),
      (m.dictionary, "entity"), (m.entity, "entity")]) ++
  (insertions I).flatMap (fun i => [(i.before, "Dictionary"), (i.after, "Dictionary"),
      (i.before, "Collection"), (i.before, "entity"), (i.after, "Collection"), (i.after, "entity")] ++
      i.keyEntitySet.map (fun (_, e) => (e, "entity"))) ++
  (removals I).flatMap (fun r => [(r.before, "Dictionary"), (r.after, "Dictionary"),
      (r.before, "Collection"), (r.before, "entity"), (r.after, "Collection"), (r.after, "entity")])

/-- All constraints D9-D12 hold. -/
def constraintsOk (I : List DStmt) : Bool := D9 I && D10 I && D11 I && D12 I

/-! ## Contents of a dictionary (§3.2, §3.3, completeness note of §7.2) -/

/-- Insert pairs with "update semantics": "a new pair replaces an existing pair with the same
key". -/
def insertPairs (c : List (Key × QName)) (kvs : List (Key × QName)) : List (Key × QName) :=
  c.filter (fun (k, _) => !(kvs.map (·.1)).contains k) ++ kvs

/-- Remove keys: "the removal of the set of pairs corresponding to keys key_1...key_n"; "there
is no constraint stating that removed keys had to be present". -/
def removeKeys (c : List (Key × QName)) (ks : List Key) : List (Key × QName) :=
  c.filter (fun (k, _) => !ks.contains k)

/-- §7.2 note: "inferences D4 and D5, together with constraints D9, D10, D11 and D12, and the
fact that an EmptyDictionary does not contain any key-entity pairs ... guarantee completeness of
a dictionary, if it can be traced back to an EmptyDictionary through insertions and removals."
The complete contents of `d`, when it can be traced back (fuel: number of statements); `none`
otherwise. -/
def contents (lenient : Bool) (I : List DStmt) : Nat → QName → Option (List (Key × QName))
  | 0, _ => none
  | n + 1, d =>
      if (I.filterMap (hasType lenient "EmptyDictionary")).contains d then some []
      else match (insertions I).find? (·.after == d) with
        | some i => (contents lenient I n i.before).map (insertPairs · i.keyEntitySet)
        | none => match (removals I).find? (·.after == d) with
          | some r => (contents lenient I n r.before).map (removeKeys · r.keySet)
          | none => none

/-- Contents with the fuel set to the instance size. -/
def contentsOf (lenient : Bool) (I : List DStmt) (d : QName) : Option (List (Key × QName)) :=
  contents lenient I (I.length + 1) d

/-! ## Examples -/

/-- A string key. -/
def sk (s : String) : Key := ⟨s, xsdQ "string", none⟩

/-- Example 1: "d0 is an empty dictionary", "d1 is a dictionary". -/
theorem example1 :
    ((parseD .repaired "entity(d0, [prov:type='prov:EmptyDictionary' ])  // d0 is an empty dictionary
entity(d1, [prov:type='prov:Dictionary'  ])      // d1 is a dictionary, with (so far) unknown content").map
      (fun I => (I.filterMap (hasType false "EmptyDictionary"), I.filterMap (hasType false "Dictionary"))))
      = some ([nq "d0"], [nq "d1"]) := by decide +kernel

/-- Example 2: "d had the following key-entity pairs as members: ("k1", e1), ("k2", e2)". -/
theorem example2 :
    ((parseD .repaired "entity(d, [prov:type='prov:Dictionary' ])
entity(e1)
entity(e2)
prov:hadDictionaryMember(d, e1, \"k1\")
prov:hadDictionaryMember(d, e2, \"k2\")").map members) =
      some [⟨nq "d", nq "e1", sk "k1"⟩, ⟨nq "d", nq "e2", sk "k2"⟩] := by decide +kernel

/-- Example 3 text. -/
def ex3 : String := "entity(d0, [prov:type='prov:EmptyDictionary' ])    // d0 is an empty dictionary
entity(e1)
entity(e2)
entity(e3)
entity(d1, [prov:type='prov:Dictionary' ])
entity(d2, [prov:type='prov:Dictionary' ])

prov:derivedByInsertionFrom(d1, d0, {(\"k1\", e1), (\"k2\", e2)})
prov:derivedByInsertionFrom(d2, d1, {(\"k3\", e3)}, [ dcterms:description =\"A second insertion\" ])    //an insertion with optional attribute dcterms:description"

/-- Example 3: "d0 was the dictionary { }, d1 was the dictionary { ("k1", e1), ("k2", e2) },
d2 was the dictionary { ("k1", e1), ("k2", e2), ("k3", e3) }". -/
theorem example3 :
    ((parseD .repaired ex3).map (fun I =>
      [contentsOf false I (nq "d0") == some [],
       contentsOf false I (nq "d1") == some [(sk "k1", nq "e1"), (sk "k2", nq "e2")],
       contentsOf false I (nq "d2") ==
         some [(sk "k1", nq "e1"), (sk "k2", nq "e2"), (sk "k3", nq "e3")]])) =
      some [true, true, true] := by
  decide +kernel

/-- Example 4: "This is a case of update of e1 to e3 for the same key, "k1"": d2 was
{ ("k1", e3), ("k2", e2) } (as a set). -/
theorem example4 :
    ((parseD .repaired "entity(d0, [prov:type='prov:EmptyDictionary' ])
entity(e1)
entity(e2)
entity(e3)
entity(d1, [prov:type='prov:Dictionary' ])
entity(d2, [prov:type='prov:Dictionary' ])
prov:derivedByInsertionFrom(d1, d0, {(\"k1\", e1), (\"k2\", e2)})
prov:derivedByInsertionFrom(d2, d1, {(\"k1\", e3)})").map (fun I =>
      ((contentsOf false I (nq "d2")).map (setEq [(sk "k1", nq "e3"), (sk "k2", nq "e2")])))) =
      some (some true) := by decide +kernel

/-- Example 5 text (types written as strings `prov:type="prov:EmptyDictionary"`). -/
def ex5 : String := "entity(d0, [prov:type=\"prov:EmptyDictionary\"])    // d0 is an empty dictionary
entity(e1)
entity(e2)
entity(e3)
entity(d1, [prov:type=\"prov:Dictionary\"])
entity(d2, [prov:type=\"prov:Dictionary\"])
entity(d3, [prov:type=\"prov:Dictionary\"])
entity(d4, [prov:type=\"prov:Dictionary\"])

prov:derivedByInsertionFrom(d1, d0, {(\"k1\", e1), (\"k2\",e2)})
prov:derivedByInsertionFrom(d2, d1, {(\"k3\", e3)})
prov:derivedByRemovalFrom(d3, d2, {\"k1\", \"k3\"})
prov:derivedByRemovalFrom(d4, d3, {\"k1\"})"

/-- Example 5: with the string-valued types read leniently, the stated contents hold: d3 and d4
were { ("k2", e2) }; with §4.1's MUST (a QUALIFIED_NAME value) d0 is not an EmptyDictionary and
no contents follow.  See Observations. -/
theorem example5 :
    ((parseD .repaired ex5).map (fun I =>
      [contentsOf true I (nq "d3") == some [(sk "k2", nq "e2")],
       contentsOf true I (nq "d4") == some [(sk "k2", nq "e2")],
       (contentsOf false I (nq "d4")).isNone])) = some [true, true, true] := by decide +kernel

/-- Example 7. -/
theorem example7 :
    ((parseD .repaired "entity(e0)

entity(d, [prov:type='prov:Dictionary'  ])
prov:hadDictionaryMember(d, e0, \"k0\")").map members) = some [⟨nq "d", nq "e0", sk "k0"⟩] := by
  decide +kernel

/-- Example 8: the first expression `prov:derivedByInsertionFrom(id; d1, d, ...)` does not
match production [2] as printed (`(optionalIdentifier ";")?`), and matches it under the
repaired reading; the three others match both readings. -/
theorem example8 :
    parseD .literal "prov:derivedByInsertionFrom(id; d1, d, {(\"k1\", e1), (\"k2\", e2)}, [])" = none ∧
    parseD .repaired "prov:derivedByInsertionFrom(id; d1, d, {(\"k1\", e1), (\"k2\", e2)}, [])" =
      some [.insertion ⟨some (nq "id"), nq "d1", nq "d", [(sk "k1", nq "e1"), (sk "k2", nq "e2")], []⟩] ∧
    (parseD .literal " prov:derivedByInsertionFrom(d1, d, {(\"k1\", e1), (\"k2\", e2)})
 prov:derivedByInsertionFrom(d1, d, {(\"k1\", e1)})
 prov:derivedByInsertionFrom(d1, d, {(\"k1\", e1), (\"k2\", e2)}, [])").isSome = true ∧
    parseD .literal "prov:derivedByInsertionFrom(id;; d1, d, {(\"k1\", e1)})" =
      some [.insertion ⟨some (nq "id"), nq "d1", nq "d", [(sk "k1", nq "e1")], []⟩] := by
  decide +kernel

/-- Example 8's first expression is a PROV-N extensibilityExpression ([49]), as §4 ("extends
the standard PROV-N according to the principles described in the PROV-N extensibility
chapter") leads one to expect. -/
theorem example8_is_provn_extension :
    recogniseExpression "prov:derivedByInsertionFrom(id; d1, d, {(\"k1\", e1), (\"k2\", e2)}, [])"
      = true := by decide +kernel

/-- Example 9: as Example 8, for removal. -/
theorem example9 :
    parseD .literal "prov:derivedByRemovalFrom(id; d3, d, {\"k1\", \"k2\"}, [])" = none ∧
    parseD .repaired "prov:derivedByRemovalFrom(id; d3, d, {\"k1\", \"k2\"}, [])" =
      some [.removal ⟨some (nq "id"), nq "d3", nq "d", [sk "k1", sk "k2"], []⟩] ∧
    (parseD .literal "   prov:derivedByRemovalFrom(d2, d, {\"k1\", \"k2\"})
   prov:derivedByRemovalFrom(d2, d, {\"k1\"})
   prov:derivedByRemovalFrom(d2, d, {\"k1\", \"k2\"}, [])").isSome = true := by decide +kernel

/-- §7 on Example 3 with the inferred facts added: D6 holds once the memberships of d1 and d2
are added; D1 needs the corresponding hadMember facts; the constraints hold. -/
theorem example3_rules :
    ((parseD .repaired ex3).map (fun I => (D6 I, D7 I, constraintsOk I))) =
      some (false, false, true) := by decide +kernel

/-- Example 3 with the facts of D6, D7 and D4 added: those rules hold; D1 still asks for the
hadMember facts. -/
theorem example3_rules_closed :
    ((parseD .repaired (ex3 ++ "
prov:hadDictionaryMember(d1, e1, \"k1\")
prov:hadDictionaryMember(d1, e2, \"k2\")
prov:hadDictionaryMember(d2, e3, \"k3\")
prov:hadDictionaryMember(d2, e1, \"k1\")
prov:hadDictionaryMember(d2, e2, \"k2\")
wasDerivedFrom(d1, d0)
wasDerivedFrom(d2, d1)")).map (fun I => (D3 I, D4 I, D6 I, D7 I, D1 I))) =
      some (true, true, true, true, false) := by decide +kernel

/-- Constraints D9 and D10 detect their violations. -/
theorem constraints_detect_D9_D10 :
    ((parseD .repaired "prov:derivedByRemovalFrom(d2, d1, {\"k\"})
prov:hadDictionaryMember(d2, e, \"k\")").map D9) = some false ∧
    ((parseD .repaired "prov:derivedByRemovalFrom(d2, d0, {\"k\"})
prov:derivedByInsertionFrom(d2, d1, {(\"k\", e)})").map D10) = some false := by decide +kernel

/-- Constraints D11 and D12 detect their violations. -/
theorem constraints_detect_D11_D12 :
    ((parseD .repaired "prov:derivedByInsertionFrom(d2, d0, {(\"k\", e)})
prov:derivedByInsertionFrom(d2, d1, {(\"k\", e)})").map D11) = some false ∧
    ((parseD .repaired "prov:derivedByRemovalFrom(d2, d0, {\"k\"})
prov:derivedByRemovalFrom(d2, d0, {\"j\"})").map D12) = some false := by decide +kernel

/-- Appendix A.2.1: several lines of the published PROV-N excerpt are not PROV-N: an
unterminated string (`[prov:type="prov:Dictionary])`), an attribute list without brackets, the
relation name `prov:wasDerivedByRemovalFrom` (the notation defines
`prov:derivedByRemovalFrom`), and a trailing comma before `}`. -/
theorem appendixA_lines :
    recogniseExpression "entity(ex:roster_2011, [prov:type=\"prov:Dictionary])" = false ∧
    recogniseExpression "entity(ex:roster_2011_after_removals, prov:type=\"prov:Dictionary\")" = false ∧
    (parseD .repaired "prov:wasDerivedByRemovalFrom(ex:a, ex:b, {\"10\", \"12\"})").isNone = true ∧
    recogniseExpression "prov:wasDerivedByInsertionFrom(ex:a, ex:b, {(\"RF\", ex:c), })" = false ∧
    (parseD .repaired "prov:hadDictionaryMember(ex:opening_day_lineup_2011, dbpedia:Jacoby_Ellsbury, \"CF\")").isSome
      = true := by decide +kernel

end Owl2Verify.SemWeb.Full.ProvN.Dictionary
