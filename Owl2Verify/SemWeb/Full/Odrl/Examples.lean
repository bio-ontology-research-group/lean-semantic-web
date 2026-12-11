import Owl2Verify.SemWeb.Full.Odrl.Core
import Owl2Verify.SemWeb.Full.Odrl.Normalise
import Owl2Verify.SemWeb.Full.Odrl.Validity
import Owl2Verify.SemWeb.Full.Odrl.Semantics

/-!
# ODRL Information Model 2.2: the numbered examples 1 to 17

Each numbered example of the Information Model is encoded as a `Policy` value (the JSON-LD
terms `target`, `action`, ... are the corresponding properties; compact IRIs such as
`odrl:play` are the expansion of the JSON-LD tokens through the ODRL context).  Examples 6, 7,
10 and 11 are metadata snippets, encoded as `Entity` values or `External` statements.
Examples that are only partly Policies (the two Constraint documents of Example 15) are the
policy's constraint store.  Examples 18 to 35 are in `Examples2.lean`.
-/

namespace Owl2Verify.SemWeb.Full.Odrl.Examples

open Owl2Verify.SemWeb.Full.Odrl

/-! ## Helpers -/

/-- Equality of lists as sets. -/
def listEquiv {α : Type} [BEq α] (a b : List α) : Bool := a.all b.contains && b.all a.contains

mutual
/-- Equality of rules up to the order of the values of each property. -/
def Rule.equiv : Rule → Rule → Bool
  | .node c l, .node c' l' =>
    c.kind == c'.kind && c.uid == c'.uid && listEquiv c.actions c'.actions
    && listEquiv c.relations c'.relations && listEquiv c.functions c'.functions
    && listEquiv c.constraints c'.constraints && l.length == l'.length && Rule.equivL l l'
/-- Every link of the first list has an equivalent link in the second. -/
def Rule.equivL : List (IRI × Rule) → List (IRI × Rule) → Bool
  | [], _ => true
  | (n, r) :: xs, ys => ys.any (fun p => p.1 == n && Rule.equiv r p.2) && Rule.equivL xs ys
end

/-- Equality of rule lists up to order. -/
def rulesEquiv (a b : List Rule) : Bool :=
  a.all (fun r => b.any (Rule.equiv r)) && b.all (fun r => a.any (Rule.equiv r))

/-- Equality of policies up to the order of values and rules. -/
def Policy.equiv (p q : Policy) : Bool :=
  p.ptype.canonical == q.ptype.canonical && p.uid == q.uid && listEquiv p.profile q.profile
  && listEquiv p.inheritFrom q.inheritFrom && listEquiv p.conflict q.conflict
  && rulesEquiv p.permission q.permission && rulesEquiv p.prohibition q.prohibition
  && rulesEquiv p.obligation q.obligation && listEquiv p.actions q.actions
  && listEquiv p.relations q.relations && listEquiv p.functions q.functions
  && listEquiv p.constraintStore q.constraintStore

/-- `"target": iri`. -/
def tgt (u : IRI) : IRI × Asset := ("odrl:target", Entity.ofUid u)
/-- `"assigner": iri`. -/
def asr (u : IRI) : IRI × Party := ("odrl:assigner", Entity.ofUid u)
/-- `"assignee": iri`. -/
def ase (u : IRI) : IRI × Party := ("odrl:assignee", Entity.ofUid u)
/-- `"action": name`. -/
def act (n : IRI) : ActionExpr := ActionExpr.of n

/-- A Permission with the given properties. -/
def perm (acts : List ActionExpr) (rels : List (IRI × Asset)) (fns : List (IRI × Party) := [])
    (cs : List CRef := []) (links : List (IRI × Rule) := []) : Rule :=
  .node { kind := .permission, actions := acts, relations := rels, functions := fns, constraints := cs } links
/-- A Prohibition. -/
def proh (acts : List ActionExpr) (rels : List (IRI × Asset)) (fns : List (IRI × Party) := [])
    (cs : List CRef := []) (links : List (IRI × Rule) := []) : Rule :=
  .node { kind := .prohibition, actions := acts, relations := rels, functions := fns, constraints := cs } links
/-- A Duty. -/
def duty (acts : List ActionExpr) (rels : List (IRI × Asset) := []) (fns : List (IRI × Party) := [])
    (cs : List CRef := []) (links : List (IRI × Rule) := []) : Rule :=
  .node { kind := .duty, actions := acts, relations := rels, functions := fns, constraints := cs } links

/-- An atomic constraint written inline with a single right operand. -/
def cst (l op : IRI) (r : Value) (unit : Option IRI := none) : CRef :=
  .inline (.atom { leftOperand := some l, operator := some op, rightOperand := some (.one r), unit := unit })

/-- A typed literal `{ "@value": v, "@type": t }`. -/
def typed (v t : String) : Value := .lit v (some t)

/-- An action with refinements: `{ "rdf:value": { "@id": n }, "refinement": rs }`. -/
def actR (n : IRI) (rs : List CRef) : ActionExpr := { name := n, refinement := rs }

/-- The vocabulary of the example profiles: the common vocabulary plus the terms that the
examples say their profile defines (`summary` Example 5, `runningTime` Example 16, `view` and
`foaf:age` Example 17). -/
def exVocab : Vocabulary :=
  commonVocabulary.union
    { actions := [("ex:view", ["odrl:use"])], leftOperands := ["ex:runningTime", "foaf:age"],
      relations := ["ex:summary"] }

/-- Validity configuration: every `http://example.com/odrl:profile:NN` is recognised and
declares `exVocab`. -/
def exCfg : Config where
  profiles := fun u => if u.startsWith "http://example.com/odrl:profile:" then some exVocab else none

/-- IM 2.1.1 Example 1. -/
def ex1 : Policy :=
  { ptype := .set, uid := some "http://example.com/policy:1010",
    permission := [perm [act "odrl:use"] [tgt "http://example.com/asset:9898.movie"]] }

/-- IM 2.1.2 Example 2. -/
def ex2 : Policy :=
  { ptype := .offer, uid := some "http://example.com/policy:1011",
    profile := ["http://example.com/odrl:profile:01"],
    permission := [perm [act "odrl:play"] [tgt "http://example.com/asset:9898.movie"]
      [asr "http://example.com/party:org:abc"]] }

/-- IM 2.1.3 Example 3. -/
def ex3 : Policy :=
  { ptype := .agreement, uid := some "http://example.com/policy:1012",
    profile := ["http://example.com/odrl:profile:01"],
    permission := [perm [act "odrl:play"] [tgt "http://example.com/asset:9898.movie"]
      [asr "http://example.com/party:org:abc", ase "http://example.com/party:person:billie"]] }

/-- IM 2.2.1 Example 4. -/
def ex4 : Policy :=
  { ptype := .offer, uid := some "http://example.com/policy:3333",
    profile := ["http://example.com/odrl:profile:02"],
    permission := [perm [act "odrl:display"] [tgt "http://example.com/asset:3333"]
      [asr "http://example.com/party:0001"]] }

/-- IM 2.2.1 Example 5: the target is declared an AssetCollection; `summary` is a
relation sub-property defined by the profile. -/
def ex5 : Policy :=
  { ptype := .policy, uid := some "http://example.com/policy:1011",
    profile := ["http://example.com/odrl:profile:03"],
    permission := [perm [act "odrl:index"]
      [("odrl:target", { uid := some "http://example.com/archive1011", collection := true }),
       ("ex:summary", Entity.ofUid "http://example.com/x/database")]] }

/-- IM 2.2.2 Example 6: the metadata of the asset says it is part of the collection. -/
def ex6Asset : Entity :=
  { uid := some "http://example.com/asset:111.doc", partOf := ["http://example.com/archive1011"] }

/-- IM 2.2.3 Example 7: `hasPolicy` metadata. -/
def ex7 : External :=
  { hasPolicy := [("http://example.com/asset:9999.movie", "http://example.com/policy:1010")] }

/-- IM 2.3.1 Example 8. -/
def ex8 : Policy :=
  { ptype := .agreement, uid := some "http://example.com/policy:8888",
    profile := ["http://example.com/odrl:profile:04"],
    permission := [perm [act "odrl:play"] [tgt "http://example.com/music/1999.mp3"]
      [asr "http://example.com/org/sony-music", ase "http://example.com/people/billie"]] }

/-- IM 2.3.1 Example 9: the assignee is a PartyCollection (the vCard properties are external
metadata, outside the model). -/
def ex9 : Policy :=
  { ptype := .agreement, uid := some "http://example.com/policy:777",
    profile := ["http://example.com/odrl:profile:05"],
    permission := [perm [act "odrl:use"] [tgt "http://example.com/looking-glass.ebook"]
      [("odrl:assigner", Entity.ofUid "http://example.com/org/sony-books"),
       ("odrl:assignee", { uid := some "http://example.com/team/A", collection := true })]] }

/-- IM 2.3.2 Example 10. -/
def ex10Party : Entity :=
  { uid := some "http://example.com/person/murphy", partOf := ["http://example.com/team/A"] }

/-- IM 2.3.3 Example 11: `assigneeOf` metadata. -/
def ex11 : External :=
  { assigneeOf := [("http://example.com/person/billie", "http://example.com/policy:1011")] }

/-- IM 2.4 Example 12. -/
def ex12 : Policy :=
  { ptype := .offer, uid := some "http://example.com/policy:1012",
    profile := ["http://example.com/odrl:profile:06"],
    permission := [perm [act "odrl:play"] [tgt "http://example.com/music:1012"]
      [asr "http://example.com/org:abc"]] }

/-- IM 2.5.3 Example 13. -/
def ex13 : Policy :=
  { ptype := .offer, uid := some "http://example.com/policy:6163",
    profile := ["http://example.com/odrl:profile:10"],
    permission := [perm [act "odrl:distribute"] [tgt "http://example.com/document:1234"]
      [asr "http://example.com/org:616"]
      [cst "odrl:dateTime" "odrl:lt" (typed "2018-01-01" "xsd:date")]] }

/-- IM 2.5.4 Example 14. -/
def ex14 : Policy :=
  { ptype := .offer, uid := some "http://example.com/policy:6161",
    profile := ["http://example.com/odrl:profile:10"],
    permission := [perm
      [actR "odrl:print" [cst "odrl:resolution" "odrl:lteq" (typed "1200" "xsd:integer")
        (some "http://dbpedia.org/resource/Dots_per_inch")]]
      [tgt "http://example.com/document:1234"] [asr "http://example.com/org:616"]] }

/-- IM 2.5.4 Example 15, the two Constraint documents. -/
def ex15C1 : Constraint :=
  .atom { uid := some "http://example.com/p:88/C1", leftOperand := some "odrl:media",
          operator := some "odrl:eq", rightOperand := some (.one (typed "online" "xsd:string")) }
/-- IM 2.5.4 Example 15, second Constraint document. -/
def ex15C2 : Constraint :=
  .atom { uid := some "http://example.com/p:88/C2", leftOperand := some "odrl:media",
          operator := some "odrl:eq", rightOperand := some (.one (typed "print" "xsd:string")) }

/-- IM 2.5.4 Example 15: a Logical Constraint (`xone`, `@list` of two constraint ids) refines
the action; the Constraints are declared elsewhere (here: the constraint store). -/
def ex15 : Policy :=
  { ptype := .offer, uid := some "http://example.com/policy:88",
    profile := ["http://example.com/odrl:profile:10"],
    permission := [perm
      [actR "odrl:reproduce"
        [.inline (.logical { operand := some "odrl:xone",
                             values := ["http://example.com/p:88/C1", "http://example.com/p:88/C2"] })]]
      [tgt "http://example.com/book/1999"] [asr "http://example.com/org/paisley-park"]],
    constraintStore := [ex15C1, ex15C2] }

/-- IM 2.5.5 Example 16: refinement of an AssetCollection identified by `source`. -/
def ex16Target : Entity :=
  { collection := true, source := some "http://example.com/media-catalogue",
    refinement := [cst "ex:runningTime" "odrl:lt" (typed "60" "xsd:integer")
      (some "http://qudt.org/vocab/unit/MinuteTime")] }

/-- IM 2.5.5 Example 16. -/
def ex16 : Policy :=
  { ptype := .offer, uid := some "http://example.com/policy:4444",
    profile := ["http://example.com/odrl:profile:11"],
    permission := [perm [act "odrl:play"] [("odrl:target", ex16Target)]
      [asr "http://example.com/org88"]] }

/-- IM 2.5.6 Example 17: refinement of a PartyCollection identified by `source`. -/
def ex17Assignee : Entity :=
  { collection := true, source := some "http://example.com/user44/friends",
    refinement := [cst "foaf:age" "odrl:gt" (typed "17" "xsd:integer")] }

/-- IM 2.5.6 Example 17. -/
def ex17 : Policy :=
  { ptype := .agreement, uid := some "http://example.com/policy:4444",
    profile := ["http://example.com/odrl:profile:12"],
    permission := [perm [act "ex:view"] [tgt "http://example.com/myPhotos:BdayParty"]
      [asr "http://example.com/user44", ("odrl:assignee", ex17Assignee)]] }

/-! ## Validity of examples 1 to 17 -/

/-- Examples 1 to 5, 8, 9, 12 to 17 violate no MUST requirement. -/
theorem examples_1_to_17_valid :
    ex1.validB exCfg [] = true ∧ ex2.validB exCfg [] = true ∧ ex3.validB exCfg [] = true
    ∧ ex4.validB exCfg [] = true ∧ ex5.validB exCfg [] = true ∧ ex8.validB exCfg [] = true
    ∧ ex9.validB exCfg [] = true ∧ ex12.validB exCfg [] = true ∧ ex13.validB exCfg [] = true
    ∧ ex14.validB exCfg [] = true ∧ ex15.validB exCfg [] = true ∧ ex16.validB exCfg [] = true
    ∧ ex17.validB exCfg [] = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Odrl.Examples
