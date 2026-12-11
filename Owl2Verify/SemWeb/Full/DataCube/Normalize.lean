import Owl2Verify.SemWeb.Full.DataCube.Sparql

/-!
  Owl2Verify.SemWeb.Full.DataCube.Normalize

  Section 10 of the RDF Data Cube Vocabulary: abbreviated and normalized data cubes, and the
  normalization algorithm 10.1, written as the nine SPARQL Update `INSERT ... WHERE`
  statements of the document and executed by the evaluator of `Sparql.lean`.
-/

namespace Owl2Verify.SemWeb.Full.DataCube

/-- A template triple. -/
def tt (s p o : VT) : TT := ⟨s, p, o⟩

/-! ## Phase 1: type and property closure -/

/-- 10.1 Phase 1, statement 1:
```
INSERT { ?o rdf:type qb:Observation . } WHERE { [] qb:observation ?o . };
``` -/
def p1_observation : Update :=
  { template := [tt (V "o") (C rdfType) (C (qb "Observation"))],
    body := grp [T (V "_b") (I (qb "observation")) (V "o")] }

/-- 10.1 Phase 1, statement 2:
```
INSERT { ?o rdf:type qb:Observation . ?ds rdf:type qb:DataSet . } WHERE { ?o qb:dataSet ?ds . };
``` -/
def p1_dataSet : Update :=
  { template := [tt (V "o") (C rdfType) (C (qb "Observation")),
                 tt (V "ds") (C rdfType) (C (qb "DataSet"))],
    body := grp [T (V "o") (I (qb "dataSet")) (V "ds")] }

/-- 10.1 Phase 1, statement 3:
```
INSERT { ?s rdf:type qb:Slice . } WHERE { [] qb:slice ?s. };
``` -/
def p1_slice : Update :=
  { template := [tt (V "s") (C rdfType) (C (qb "Slice"))],
    body := grp [T (V "_b") (I (qb "slice")) (V "s")] }

/-- 10.1 Phase 1, statement 4:
```
INSERT { ?cs qb:componentProperty ?p . ?p rdf:type qb:DimensionProperty . }
WHERE { ?cs qb:dimension ?p . };
``` -/
def p1_dimension : Update :=
  { template := [tt (V "cs") (C (qb "componentProperty")) (V "p"),
                 tt (V "p") (C rdfType) (C (qb "DimensionProperty"))],
    body := grp [T (V "cs") (I (qb "dimension")) (V "p")] }

/-- 10.1 Phase 1, statement 5 (`qb:measure`, `qb:MeasureProperty`). -/
def p1_measure : Update :=
  { template := [tt (V "cs") (C (qb "componentProperty")) (V "p"),
                 tt (V "p") (C rdfType) (C (qb "MeasureProperty"))],
    body := grp [T (V "cs") (I (qb "measure")) (V "p")] }

/-- 10.1 Phase 1, statement 6 (`qb:attribute`, `qb:AttributeProperty`). -/
def p1_attribute : Update :=
  { template := [tt (V "cs") (C (qb "componentProperty")) (V "p"),
                 tt (V "p") (C rdfType) (C (qb "AttributeProperty"))],
    body := grp [T (V "cs") (I (qb "attribute")) (V "p")] }

/-- The six update operations of Phase 1, in the order of the document. -/
def phase1 : List Update :=
  [p1_observation, p1_dataSet, p1_slice, p1_dimension, p1_measure, p1_attribute]

/-! ## Phase 2: push down attachment levels -/

/-- 10.1 Phase 2, "Dataset attachments":
```
INSERT { ?obs ?comp ?value } WHERE {
  ?spec qb:componentProperty ?comp ; qb:componentAttachment qb:DataSet .
  ?dataset qb:structure [qb:component ?spec]; ?comp ?value .
  ?obs qb:dataSet ?dataset. };
``` -/
def p2_dataset : Update :=
  { template := [tt (V "obs") (V "comp") (V "value")],
    body := grp [
      T (V "spec") (I (qb "componentProperty")) (V "comp"),
      T (V "spec") (I (qb "componentAttachment")) (C (qb "DataSet")),
      T (V "dataset") (I (qb "structure")) (V "_b"),
      T (V "_b") (I (qb "component")) (V "spec"),
      Tv (V "dataset") "comp" (V "value"),
      T (V "obs") (I (qb "dataSet")) (V "dataset")] }

/-- 10.1 Phase 2, "Slice attachments":
```
INSERT { ?obs ?comp ?value } WHERE {
  ?spec qb:componentProperty ?comp; qb:componentAttachment qb:Slice .
  ?dataset qb:structure [qb:component ?spec]; qb:slice ?slice .
  ?slice ?comp ?value; qb:observation ?obs . };
``` -/
def p2_slice : Update :=
  { template := [tt (V "obs") (V "comp") (V "value")],
    body := grp [
      T (V "spec") (I (qb "componentProperty")) (V "comp"),
      T (V "spec") (I (qb "componentAttachment")) (C (qb "Slice")),
      T (V "dataset") (I (qb "structure")) (V "_b"),
      T (V "_b") (I (qb "component")) (V "spec"),
      T (V "dataset") (I (qb "slice")) (V "slice"),
      Tv (V "slice") "comp" (V "value"),
      T (V "slice") (I (qb "observation")) (V "obs")] }

/-- 10.1 Phase 2, "Dimension values on slices":
```
INSERT { ?obs ?comp ?value } WHERE {
  ?spec qb:componentProperty ?comp .
  ?comp a qb:DimensionProperty .
  ?dataset qb:structure [qb:component ?spec]; qb:slice ?slice .
  ?slice ?comp ?value; qb:observation ?obs }
``` -/
def p2_sliceDimensions : Update :=
  { template := [tt (V "obs") (V "comp") (V "value")],
    body := grp [
      T (V "spec") (I (qb "componentProperty")) (V "comp"),
      isA (V "comp") (qb "DimensionProperty"),
      T (V "dataset") (I (qb "structure")) (V "_b"),
      T (V "_b") (I (qb "component")) (V "spec"),
      T (V "dataset") (I (qb "slice")) (V "slice"),
      Tv (V "slice") "comp" (V "value"),
      T (V "slice") (I (qb "observation")) (V "obs")] }

/-- The three update operations of Phase 2. -/
def phase2 : List Update := [p2_dataset, p2_slice, p2_sliceDimensions]

/-- The normalization algorithm: Phase 1, then Phase 2 (10.1: "two sets of SPARQL Update
operations which should be applied in turn"). -/
def normalize (g : Graph) : Graph :=
  applyUpdates phase2 (applyUpdates phase1 g)

/-- Normalization after full RDFS closure instead of Phase 1 ("Data Cube processors MAY apply
full RDFS closure in place of the update operation defined here"); the closure function is a
parameter. -/
def normalizeWith (closure : Graph → Graph) (g : Graph) : Graph :=
  applyUpdates phase2 (closure g)

/-! ## Structural facts: normalization only adds triples -/

theorem mem_add (g : Graph) (t t' : Triple) (h : t ∈ g) : t ∈ g.add t' := by
  unfold Graph.add
  split <;> simp_all

theorem mem_addAll (ts : List Triple) : ∀ (g : Graph) (t : Triple), t ∈ g → t ∈ g.addAll ts := by
  induction ts with
  | nil => intro g t h; simpa [Graph.addAll] using h
  | cons a ts ih =>
    intro g t h
    simp only [Graph.addAll, List.foldl_cons]
    exact ih _ _ (mem_add g t a h)

theorem Update.apply_mono (u : Update) (g : Graph) (cfg : Cfg) (t : Triple) (h : t ∈ g) :
    t ∈ u.apply g cfg := by
  unfold Update.apply
  exact mem_addAll _ _ _ h

theorem applyUpdates_mono (us : List Update) : ∀ (g : Graph) (cfg : Cfg) (t : Triple),
    t ∈ g → t ∈ applyUpdates us g cfg := by
  induction us with
  | nil => intro g cfg t h; simpa [applyUpdates] using h
  | cons u us ih =>
    intro g cfg t h
    simp only [applyUpdates, List.foldl_cons]
    exact ih (u.apply g cfg) cfg t (Update.apply_mono u g cfg t h)

/-- Normalization is monotone: the original triples are kept ("INSERT" only adds). -/
theorem normalize_mono (g : Graph) (t : Triple) (h : t ∈ g) : t ∈ normalize g := by
  unfold normalize
  exact applyUpdates_mono _ _ _ _ (applyUpdates_mono _ _ _ _ h)

end Owl2Verify.SemWeb.Full.DataCube
