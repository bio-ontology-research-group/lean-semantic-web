import Owl2Verify.SemWeb.Full.Sssom.OboGraphs
/-!
  Owl2Verify.SemWeb.Full.Sssom.OboMeta

  OBO Graphs `meta` objects in full:

  * nested `meta` of property values (the schema's `Meta` definition puts a `meta` reference
    in every property value: definition, synonyms, xrefs, basicPropertyValues), kept by a
    decoder (`decMetaN`) that agrees with `decMeta` once the nesting is forgotten;
  * README-owlmapping, "Meta objects": "Each element Meta object corresponds to an Annotation in
    OWL", reified for edges and axioms; synonyms from OBO `synonym: "VAL" SCOPE [XREFS]` lines,
    with the SCOPE-to-property table and the annotation properties of the OBO to OWL
    translation as a parameter (`OboVocab`, defined in the OBO format specification 5.8).
-/

namespace Owl2Verify.SemWeb.Full.Sssom.Obo

/-! ## Nested meta -/

mutual
/-- A property value with its own (optional) `meta`. -/
inductive PVN where
  | mk (pv : PV) (nestedMeta : Option MetaN)
/-- A `meta` object whose property values carry their nested `meta`. -/
inductive MetaN where
  | mk (definition : Option PVN) (comments subsets : List String) (xrefs synonyms bpvs : List PVN)
      (version : Option String) (deprecated : Option Bool)
end

namespace PVN
def pv : PVN → PV | .mk p _ => p
def nestedMeta : PVN → Option MetaN | .mk _ m => m
end PVN

namespace MetaN
def definition : MetaN → Option PVN | .mk d _ _ _ _ _ _ _ => d
def comments : MetaN → List String | .mk _ c _ _ _ _ _ _ => c
def synonyms : MetaN → List PVN | .mk _ _ _ _ s _ _ _ => s
def xrefs : MetaN → List PVN | .mk _ _ _ x _ _ _ _ => x
def bpvs : MetaN → List PVN | .mk _ _ _ _ _ b _ _ => b

/-- Forget the nested `meta` objects. -/
def forget : MetaN → Meta
  | .mk d c s x y b v dep =>
    { definition := d.map PVN.pv, comments := c, subsets := s, xrefs := x.map PVN.pv,
      synonyms := y.map PVN.pv, basicPropertyValues := b.map PVN.pv, version := v, deprecated := dep }
end MetaN

/-- A `meta` object, its property values decoded by `f`. -/
def metaWith (f : List (String × J) → PVN) (o : List (String × J)) : MetaN :=
  .mk (((field "definition" o).bind asObj).map f) (fStrs "comments" o) (fStrs "subsets" o)
    ((fObjs "xrefs" o).map f) ((fObjs "synonyms" o).map f)
    ((fObjs "basicPropertyValues" o).map f) (fStr "version" o) ((field "deprecated" o).bind asBool)

/-- Decode a property value and its nested `meta` (`fuel` bounds the nesting depth). -/
def decPVN : Nat → List (String × J) → PVN
  | 0, o => .mk (decPV o) none
  | n + 1, o => .mk (decPV o) (((field "meta" o).bind asObj).map (metaWith (decPVN n)))

/-- Decode a `meta` object with the nested `meta` of its property values. -/
def decMetaN (n : Nat) (o : List (String × J)) : MetaN := metaWith (decPVN n) o

mutual
/-- Nesting depth of a JSON value (enough fuel for `decMetaN`). -/
def J.depth : J → Nat
  | .arr xs => depthL xs + 1
  | .obj kvs => depthKV kvs + 1
  | _ => 0
def depthL : List J → Nat
  | [] => 0
  | x :: xs => max x.depth (depthL xs)
def depthKV : List (String × J) → Nat
  | [] => 0
  | (_, v) :: r => max v.depth (depthKV r)
end

/-- Decode a `meta` object with all its nesting. -/
def decMetaFull (o : List (String × J)) : MetaN := decMetaN (depthKV o) o

theorem decPVN_pv (n : Nat) (o : List (String × J)) : (decPVN n o).pv = decPV o := by
  cases n <;> rfl

/-- Forgetting the nesting gives the decoder of `OboGraphs`. -/
theorem decMetaN_forget (n : Nat) (o : List (String × J)) : (decMetaN n o).forget = decMeta o := by
  unfold decMetaN metaWith
  simp only [MetaN.forget, decMeta, Option.map_map, List.map_map]
  have h : (PVN.pv ∘ decPVN n) = decPV := funext (decPVN_pv n)
  simp [h]

/-- A synonym with its own `meta` (a comment and an xref on the synonym): the nested object is
kept. -/
example :
    let o : List (String × J) := [("synonyms", .arr [.obj [("pred", .str "hasExactSynonym"),
      ("val", .str "intracellular membrane-enclosed organelle"), ("xrefs", .arr []),
      ("meta", .obj [("comments", .arr [.str "from GOC"]),
                     ("xrefs", .arr [.obj [("val", .str "GOC:mah")]])])]])]
    ((decMetaFull o).synonyms.map fun p => (p.pv.val, p.nestedMeta.map MetaN.comments,
        p.nestedMeta.map fun m => m.xrefs.map (fun x => x.pv.val))) =
      [(some "intracellular membrane-enclosed organelle", some ["from GOC"], some [some "GOC:mah"])] := by
  decide +kernel

/-! ## Meta objects as OWL annotations -/

/-- What the OBO to OWL translation (OBO format specification, section 5.8) fixes: the
annotation properties of definitions, comments, subsets, cross-references and the
`deprecated` flag, and the annotation property of each synonym SCOPE (`EXACT`, `NARROW`,
`BROAD`, `RELATED`). -/
structure OboVocab where
  definition : String
  comment : String
  inSubset : String
  hasDbXref : String
  deprecated : String
  scopePred : String → Option String

/-- README-owlmapping, "Synonym Meta objects": the OBO line `synonym: "VAL" SCOPE [XREF1, ...,
XREFn]` becomes `{pred: PRED, val: VAL, xrefs: [XREF1, ..., XREFn]}` where PRED is the
property of SCOPE. -/
def synonymOfObo (V : OboVocab) (val scope : String) (xrefs : List String) : Option PV :=
  (V.scopePred scope).map fun p => { pred := some p, val := some val, xrefs := xrefs }

/-- An OWL annotation: property, value, and annotations on the annotation (the property
value's own xrefs, as `hasDbXref` annotations, and its nested `meta`). -/
inductive Ann where
  | mk (prop : String) (val : String) (sub : List Ann)

def Ann.prop : Ann → String | .mk p _ _ => p
def Ann.val : Ann → String | .mk _ v _ => v
def Ann.sub : Ann → List Ann | .mk _ _ s => s

mutual
/-- The annotation of one property value under property `prop` (the value's own `pred` when
it has one). -/
def pvAnn (V : OboVocab) (prop : String) : PVN → List Ann
  | .mk p m =>
    match p.val with
    | none => []
    | some v => [.mk (p.pred.getD prop) v (p.xrefs.map (fun x => .mk V.hasDbXref x []) ++ metaAnnsOpt V m)]
/-- "Each element Meta object corresponds to an Annotation in OWL". -/
def metaAnns (V : OboVocab) : MetaN → List Ann
  | .mk d c s x y b _ dep =>
    optAnn V V.definition d ++ c.map (fun v => .mk V.comment v []) ++ s.map (fun v => .mk V.inSubset v []) ++
    pvAnns V V.hasDbXref x ++ pvAnns V "" y ++ pvAnns V "" b ++
    (if dep = some true then [.mk V.deprecated "true" []] else [])
def metaAnnsOpt (V : OboVocab) : Option MetaN → List Ann
  | none => []
  | some m => metaAnns V m
def optAnn (V : OboVocab) (prop : String) : Option PVN → List Ann
  | none => []
  | some p => pvAnn V prop p
def pvAnns (V : OboVocab) (prop : String) : List PVN → List Ann
  | [] => []
  | p :: ps => pvAnn V prop p ++ pvAnns V prop ps
end

/-- An OWL statement of the mapping with annotations: an annotation assertion on an entity (the
meta of a graph document, graph or node) or the annotations of an OWL statement (the meta of an edge
or a logical axiom: "the Meta object corresponds to reification in RDF/OWL"). -/
inductive AnnAx where
  | assertion (subject : String) (a : Ann)
  | onAxiom (axiomKey : String) (a : Ann)

/-- Meta of a node (or graph): annotation assertions on its identifier. -/
def nodeMetaAxioms (V : OboVocab) (id : String) (m : MetaN) : List AnnAx :=
  (metaAnns V m).map (AnnAx.assertion id)

/-- Meta of an edge or OWL statement: annotations of that statement (reification). -/
def axiomMetaAxioms (V : OboVocab) (key : String) (m : MetaN) : List AnnAx :=
  (metaAnns V m).map (AnnAx.onAxiom key)

/-- A vocabulary as in the OBO format specification, used for the check. -/
def demoVocab : OboVocab where
  definition := "http://purl.obolibrary.org/obo/IAO_0000115"
  comment := "http://www.w3.org/2000/01/rdf-schema#comment"
  inSubset := "http://www.geneontology.org/formats/oboInOwl#inSubset"
  hasDbXref := "http://www.geneontology.org/formats/oboInOwl#hasDbXref"
  deprecated := "http://www.w3.org/2002/07/owl#deprecated"
  scopePred := fun s =>
    if s = "EXACT" then some "hasExactSynonym" else if s = "NARROW" then some "hasNarrowSynonym"
    else if s = "BROAD" then some "hasBroadSynonym" else if s = "RELATED" then some "hasRelatedSynonym"
    else none

/-- README-owlmapping's synonym example: `synonym: "intracellular membrane-enclosed organelle"
EXACT []` gives `pred: "hasExactSynonym"`; its annotation, and a definition with an xref. -/
example :
    synonymOfObo demoVocab "intracellular membrane-enclosed organelle" "EXACT" [] =
      some { pred := some "hasExactSynonym", val := some "intracellular membrane-enclosed organelle" } ∧
    ((metaAnns demoVocab (.mk (some (.mk { val := some "A membrane.", xrefs := ["GOC:go_curators"] } none)) [] [] []
        [.mk { pred := some "hasExactSynonym", val := some "organelle" } none] [] none none)).map
      fun a => (a.prop, a.val, a.sub.map Ann.prop)) =
      [("http://purl.obolibrary.org/obo/IAO_0000115", "A membrane.",
          ["http://www.geneontology.org/formats/oboInOwl#hasDbXref"]),
       ("hasExactSynonym", "organelle", [])] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Sssom.Obo
