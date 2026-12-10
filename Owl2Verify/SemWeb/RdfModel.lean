/-!
  Owl2Verify.SemWeb.RdfModel

  Audit of the RDF data-model and algorithm layer:
  * RDF 1.1 Concepts and Abstract Syntax (W3C REC 25 Feb 2014), §3.3 literal term
    equality and language tags, §3.6 graph isomorphism;
  * A Direct Mapping of Relational Data to RDF (W3C REC 27 Sep 2012), §3 (normative
    definition), Appendix A (denotational "Direct Mapping Algebra") and Appendix B
    (Datalog rules);
  * RDF Dataset Canonicalization RDFC-1.0 (W3C REC 21 May 2024), §3.1, §4.4.3, §4.6.3,
    §4.7.3, §4.8.3.

  Self-contained, core Lean 4 only.  Every modelling simplification is stated in a
  comment next to the definition it concerns.

  Status of the texts (revised after independent review):
  * Direct Mapping §3 is the only normative definition; §2, Appendix A and Appendix B are
    informative.  Parts DM-1 and DM-2 are therefore defects of the informative Appendix A
    only; normative §3 is not affected.  DM-1 depends on reading "a BlankNode unique to r"
    as unique to a row *value*; under the occurrence reading (`dmAocc`) Appendix A agrees
    with §3 on the DM-1 witnesses.  DM-2 holds under both readings.
  * DM-3 shows an IRI coincidence; §3 states no injectivity requirement for generated IRIs.
  * RDFC-1.0 (Part 3), LEAN GAP: Hash N-Degree Quads (§4.8.3) and steps 5.3/5.4 of §4.4.3 are
    NOT transcribed.  The file certifies only: n0 and n1 are not automorphic, they have
    equal first-degree hash inputs, the swap σ = (n0 n1) is compatible with their §4.7.3
    related records (related nodes kept as node numbers, not as the identifier or hash
    string §4.7.3 actually appends), and the two possible labellings of the tie differ.
    That RDFC-1.0 actually ties n0 and n1 and breaks the tie by input order is argued in
    English and supported by w3c/rdf-canon#233 (open, label ErratumRaised), not proved.
-/

namespace Owl2Verify.SemWeb.RdfModel

/-! ## Part 0. RDF terms, triples, graphs and graph isomorphism (RDF 1.1 Concepts §3, §3.6) -/

/-- Keys for blank nodes.  RDF gives blank nodes no internal structure; the key only says
    *which* blank node a mapping definition produces, so that we can tell whether two
    definitions produce the same or different blank nodes.
    * `occ t vals n` : the blank node Appendix B's `generateRowBlankNode(t, vals, n, ·)`
      produces for the `n`-th occurrence (0-based) of row `vals` in table `t`.  This is
      also our reading of §3 "a fresh blank node that is unique to this row".
    * `row r` : the blank node Appendix A's `φ(r)` ("a BlankNode unique to r") produces,
      where a Row is, per Appendix A [4], `Set((ColumnName, CellValue))`: it is a function
      of the column/value association only.
    * `id n` : a plain blank node. -/
inductive BKey where
  | occ (table : String) (vals : List (Option Nat)) (n : Nat)
  | row (r : List (String × Option Nat))
  | id (n : Nat)
  deriving DecidableEq, Repr

/-- RDF terms.  A literal is (lexical form, datatype IRI, optional language tag),
    RDF 1.1 Concepts §3.3. -/
inductive Term where
  | iri (s : String)
  | lit (lex : String) (dt : String) (lang : Option String)
  | bnode (k : BKey)
  deriving DecidableEq, Repr

structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr

/-- An RDF graph is a set of triples; we represent it by a list read as a set
    (only membership is ever used). -/
abbrev Graph := List Triple

def Term.isBlank : Term → Bool
  | .bnode _ => true
  | _ => false

/-- RDF 1.1 Concepts §3.1: "The set of nodes of an RDF graph is the set of subjects and
    objects of triples in the graph." -/
def nodes (G : Graph) : List Term := G.flatMap (fun t => [t.s, t.o])

/-- RDF 1.1 Concepts §3.6, transcribed: G and G' are isomorphic if there is a bijection M
    between the sets of nodes of the two graphs such that M maps blank nodes to blank
    nodes, M(lit)=lit and M(iri)=iri for nodes of G, and (s,p,o) ∈ G iff (M s, p, M o) ∈ G'.
    M is a total function that is injective on `nodes G` and onto `nodes H`. -/
def Iso (G H : Graph) : Prop :=
  ∃ M : Term → Term,
    (∀ x ∈ nodes G, ∀ y ∈ nodes G, M x = M y → x = y) ∧
    (∀ y ∈ nodes H, ∃ x ∈ nodes G, M x = y) ∧
    (∀ x ∈ nodes G, x.isBlank = true → (M x).isBlank = true) ∧
    (∀ x ∈ nodes G, x.isBlank = false → M x = x) ∧
    (∀ s ∈ nodes G, ∀ p, ∀ o ∈ nodes G, (Triple.mk s p o ∈ G ↔ Triple.mk (M s) p (M o) ∈ H))

theorem mem_nodes_s {G : Graph} {t : Triple} (h : t ∈ G) : t.s ∈ nodes G := by
  unfold nodes; rw [List.mem_flatMap]; exact ⟨t, h, by simp⟩

theorem mem_nodes_o {G : Graph} {t : Triple} (h : t ∈ G) : t.o ∈ nodes G := by
  unfold nodes; rw [List.mem_flatMap]; exact ⟨t, h, by simp⟩

/-- Positive check: the definition is reflexive. -/
theorem iso_refl (G : Graph) : Iso G G :=
  ⟨id, fun _ _ _ _ h => h, fun y hy => ⟨y, hy, rfl⟩, fun _ _ h => h, fun _ _ _ => rfl,
   fun _ _ _ _ _ => Iff.rfl⟩

/-- Nodes are mapped to nodes. -/
theorem iso_maps_nodes {G H : Graph} {M : Term → Term}
    (htr : ∀ s ∈ nodes G, ∀ p, ∀ o ∈ nodes G, (Triple.mk s p o ∈ G ↔ Triple.mk (M s) p (M o) ∈ H))
    {x : Term} (hx : x ∈ nodes G) : M x ∈ nodes H := by
  unfold nodes at hx; rw [List.mem_flatMap] at hx
  obtain ⟨⟨s, p, o⟩, ht, hmem⟩ := hx
  have hs : s ∈ nodes G := mem_nodes_s ht
  have ho : o ∈ nodes G := mem_nodes_o ht
  have h' := (htr s hs p o ho).1 ht
  simp at hmem
  rcases hmem with rfl | rfl
  · exact mem_nodes_s h'
  · exact mem_nodes_o h'

/-- Positive check: the definition is transitive. -/
theorem iso_trans {G H K : Graph} (h1 : Iso G H) (h2 : Iso H K) : Iso G K := by
  obtain ⟨M1, i1, s1, b1, f1, t1⟩ := h1
  obtain ⟨M2, i2, s2, b2, f2, t2⟩ := h2
  refine ⟨fun x => M2 (M1 x), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy h
    exact i1 x hx y hy (i2 _ (iso_maps_nodes t1 hx) _ (iso_maps_nodes t1 hy) h)
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := s2 z hz
    obtain ⟨x, hx, rfl⟩ := s1 y hy
    exact ⟨x, hx, rfl⟩
  · intro x hx hb
    exact b2 _ (iso_maps_nodes t1 hx) (b1 x hx hb)
  · intro x hx hb
    have e1 := f1 x hx hb
    have hm := iso_maps_nodes t1 hx
    rw [e1] at hm
    show M2 (M1 x) = x
    rw [e1]
    exact f2 x hm hb
  · intro s hs p o ho
    exact (t1 s hs p o ho).trans (t2 _ (iso_maps_nodes t1 hs) p _ (iso_maps_nodes t1 ho))

/-- A triple without blank nodes is preserved by isomorphism. -/
theorem iso_ground_mem {G H : Graph} (h : Iso G H) {t : Triple} (ht : t ∈ G)
    (hs : t.s.isBlank = false) (ho : t.o.isBlank = false) : t ∈ H := by
  obtain ⟨M, _, _, _, f, tr⟩ := h
  have hsn := mem_nodes_s ht
  have hon := mem_nodes_o ht
  have := (tr t.s hsn t.p t.o hon).1 (by cases t; exact ht)
  rw [f _ hsn hs, f _ hon ho] at this
  exact this

def rdfType : Term := .iri "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"

/-- If G has two distinct subjects of `rdf:type c` (where `c` is an IRI) and every such
    subject in H is the same node, G and H are not isomorphic. -/
theorem not_iso_two_typed {G H : Graph} {c b1 b2 : Term} (hc : c.isBlank = false)
    (hne : b1 ≠ b2) (h1 : Triple.mk b1 rdfType c ∈ G) (h2 : Triple.mk b2 rdfType c ∈ G)
    (hH : ∃ u, ∀ x, Triple.mk x rdfType c ∈ H → x = u) : ¬ Iso G H := by
  intro ⟨M, inj, _, _, f, tr⟩
  obtain ⟨u, hu⟩ := hH
  have n1 := mem_nodes_s h1
  have n2 := mem_nodes_s h2
  have nc := mem_nodes_o h1
  have e1 := (tr b1 n1 rdfType c nc).1 h1
  have e2 := (tr b2 n2 rdfType c nc).1 h2
  rw [f c nc hc] at e1 e2
  have := hu _ e1
  have := hu _ e2
  exact hne (inj b1 n1 b2 n2 (by simp_all))

/-- If some node of G is typed with both IRIs c1 and c2, so is some node of any graph
    isomorphic to G. -/
theorem iso_double_typed {G H : Graph} {c1 c2 : Term} (h : Iso G H)
    (hc1 : c1.isBlank = false) (hc2 : c2.isBlank = false)
    (hG : ∃ x, Triple.mk x rdfType c1 ∈ G ∧ Triple.mk x rdfType c2 ∈ G) :
    ∃ y, Triple.mk y rdfType c1 ∈ H ∧ Triple.mk y rdfType c2 ∈ H := by
  obtain ⟨M, _, _, _, f, tr⟩ := h
  obtain ⟨x, h1, h2⟩ := hG
  have nx := mem_nodes_s h1
  have n1 := mem_nodes_o h1
  have n2 := mem_nodes_o h2
  have e1 := (tr x nx rdfType c1 n1).1 h1
  have e2 := (tr x nx rdfType c2 n2).1 h2
  rw [f c1 n1 hc1] at e1
  rw [f c2 n2 hc2] at e2
  exact ⟨M x, e1, e2⟩

/-- Number of distinct triples (a graph is a set). -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

/-! ## Part 1. Language tags (RDF 1.1 Concepts §3.3)

  "Lexical representations of language tags MAY be converted to lower case. The value
   space of language tags is always in lower case."
  "Literal term equality: Two literals are term-equal (the same RDF literal) if and only
   if the two lexical forms, the two datatype IRIs, and the two language tags (if any)
   compare equal, character by character."                                          -/

def rdfLangString : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"

/-- ASCII lower-casing (BCP 47 tags are ASCII). -/
def lowerAscii (s : String) : String := String.ofList (s.toList.map Char.toLower)

/-- The MAY-conversion of §3.3 applied to every literal of a graph. -/
def lowerTagTerm : Term → Term
  | .lit l d (some t) => .lit l d (some (lowerAscii t))
  | x => x

def lowerTags (G : Graph) : Graph := G.map (fun t => ⟨lowerTagTerm t.s, t.p, lowerTagTerm t.o⟩)

def exS : Term := .iri "http://example.org/s"
def exP : Term := .iri "http://example.org/p"
def chatFr : Term := .lit "chat" rdfLangString (some "fr")
def chatFR : Term := .lit "chat" rdfLangString (some "FR")

/-- Witness graph, as a Turtle/N-Triples parser builds it from
    `<s> <p> "chat"@fr . <s> <p> "chat"@FR .` without case conversion. -/
def gLang : Graph := [⟨exS, exP, chatFr⟩, ⟨exS, exP, chatFR⟩]

/-- Under RDF 1.1 term equality the two literals are different RDF terms, so the graph has
    two triples; after the permitted lower-casing it has one. -/
theorem lang_term_equality_split :
    chatFr ≠ chatFR ∧ (dedup gLang).length = 2 ∧ (dedup (lowerTags gLang)).length = 1 := by
  decide

/-- The two conformant processings of the same document give non-isomorphic graphs. -/
theorem lang_lowercasing_not_iso : ¬ Iso gLang (lowerTags gLang) := by
  intro h
  have := iso_ground_mem h (t := ⟨exS, exP, chatFR⟩) (by decide) rfl rfl
  revert this; decide

/-- RDF 1.2 Concepts §3.3 repair: language tags compared by ASCII case-insensitive
    matching.  Under it the two literals are term-equal. -/
def termEq12 : Term → Term → Bool
  | .lit l d (some t), .lit l' d' (some t') => l == l' && d == d' && lowerAscii t == lowerAscii t'
  | x, y => x == y

theorem lang_rdf12_repair : termEq12 chatFr chatFR = true := by decide

/-! ## Part 2. A Direct Mapping of Relational Data to RDF

  Modelling simplifications (all parts of Part 2):
  * cell values are natural numbers (SQL INTEGER), so SQL `=` is `Nat` equality and the
    R2RML natural mapping gives `"n"^^xsd:integer` with canonical lexical form `toString n`;
    collations, other datatypes and negative numbers are not modelled;
  * IRIs are kept relative (as §3 generates them); resolution against a base IRI is a
    fixed prefixing for the IRIs used here and does not affect any statement below;
  * percent-encoding (R2RML §7.3 "IRI-safe version") escapes every ASCII character not in
    RFC 3987 `iunreserved` (ALPHA / DIGIT / "-" / "." / "_" / "~"); non-ASCII characters
    are left unchanged (they are `ucschar`, hence also unreserved, except a few ranges
    we never use);
  * a database is a list of tables; a table body is a list read as a multiset
    (Appendix A [3] "Body ::= MultiSet(Row)"; §3 talks of "each row in a table");
  * foreign keys are given by column positions and a target-table position. -/

structure FK where
  src : List Nat       -- referencing columns (positions in this table)
  tgt : Nat            -- referenced table (position in the database)
  tgtCols : List Nat   -- referenced <unique column list>
  deriving DecidableEq, Repr

structure Table where
  name : String
  cols : List String
  pk : List Nat              -- [] = no primary key
  fks : List FK
  body : List (List (Option Nat))   -- `none` = NULL
  deriving Repr

abbrev DB := List Table

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- R2RML §7.3 IRI-safe version, restricted to ASCII as stated above. -/
def encChar (c : Char) : String :=
  if c.isAlphanum || c = '-' || c = '.' || c = '_' || c = '~' || c.toNat ≥ 128 then
    c.toString
  else
    "%" ++ (hexDigit (c.toNat / 16)).toString ++ (hexDigit (c.toNat % 16)).toString

def ue (s : String) : String := String.join (s.toList.map encChar)

def xsdInteger : String := "http://www.w3.org/2001/XMLSchema#integer"

def cell (row : List (Option Nat)) (i : Nat) : Option Nat := (row[i]?).getD none

def colName (t : Table) (i : Nat) : String := t.cols[i]?.getD ""

def natLit (v : Nat) : Term := .lit (toString v) xsdInteger none

/-- §3 "row node" for a table with a primary key: table name, '/', then for each PK column
    `col=value`, separated by ';'. -/
def pkIRI (t : Table) (row : List (Option Nat)) : String :=
  ue t.name ++ "/" ++ ";".intercalate (t.pk.map fun i =>
    ue (colName t i) ++ "=" ++ ue (match cell row i with | some v => toString v | none => ""))

/-- §3 "table IRI". -/
def tableIRI (t : Table) : Term := .iri (ue t.name)

/-- §3 "literal property IRI": table name, '#', column name. -/
def litProp (t : Table) (i : Nat) : Term := .iri (ue t.name ++ "#" ++ ue (colName t i))

/-- §3 "reference property IRI": table name, the string '#ref-', the FK columns separated
    by ';'. -/
def refProp (t : Table) (fk : FK) : Term :=
  .iri (ue t.name ++ "#ref-" ++ ";".intercalate (fk.src.map fun i => ue (colName t i)))

def withIdx {α : Type} (l : List α) : List (Nat × α) := (List.range l.length).zip l

def noNulls (row : List (Option Nat)) (cs : List Nat) : Bool :=
  cs.all (fun i => (cell row i).isSome)

def fkMatch (row : List (Option Nat)) (fk : FK) (row2 : List (Option Nat)) : Bool :=
  (fk.src.zip fk.tgtCols).all (fun (i, j) => cell row i == cell row2 j)

/-! ### §3 (normative) and Appendix B (rules): occurrence-indexed row nodes -/

/-- §3 "row node" / Appendix B `generateRowIRI` and `generateRowBlankNode`.  For a table
    without PK the `k`-th row of the body is the `n`-th occurrence of its value list,
    `n = count of equal rows before position k`; Appendix B.1.2 creates one blank node per
    occurrence (`card(r, l, U), V ≤ U, generateRowBlankNode(r, l, V, S)`). -/
def rowNodeB (t : Table) (k : Nat) (row : List (Option Nat)) : Term :=
  if t.pk = [] then .bnode (.occ t.name row ((t.body.take k).count row))
  else .iri (pkIRI t row)

/-- §3 "row graph": the row type triple; a reference triple for each foreign key with no
    NULL column (object: the row node of the referenced row, found with SQL `=`); a
    literal triple for each non-NULL column.  Appendix B.1-B.3 give the same triples. -/
def rowGraphB (db : DB) (t : Table) (k : Nat) (row : List (Option Nat)) : Graph :=
  let s := rowNodeB t k row
  [⟨s, rdfType, tableIRI t⟩] ++
  ((List.range t.cols.length).filterMap fun i =>
      (cell row i).map fun v => ⟨s, litProp t i, natLit v⟩) ++
  (t.fks.flatMap fun fk =>
    if noNulls row fk.src then
      match db[fk.tgt]? with
      | some t2 => (withIdx t2.body).filterMap fun (k2, row2) =>
          if fkMatch row fk row2 then some ⟨s, refProp t fk, rowNodeB t2 k2 row2⟩ else none
      | none => []
    else [])

/-- §3 "direct graph": union of table graphs, each the union of its row graphs. -/
def dmS3 (db : DB) : Graph :=
  db.flatMap fun t => (withIdx t.body).flatMap fun (k, row) => rowGraphB db t k row

/-! ### Appendix A (Direct Mapping Algebra, [37]-[47]) -/

/-- Appendix A [18] `lexicals`: "the set of columns that do not constitute a unary
    foreign key". -/
def isUnaryFKCol (t : Table) (i : Nat) : Bool := t.fks.any (fun fk => fk.src == [i])

/-- Appendix A [37] φ under the **value reading**: if the table has a PK, the PK IRI;
    "else a BlankNode unique to r", with r read as a Row *value*
    `Set((ColumnName, CellValue))` (A [4]).  Appendix A's wording does not settle whether
    "unique to r" means unique to the value or to the occurrence in the multiset body
    (A [3]); `phiAocc`/`dmAocc` below model the occurrence reading.  The table is taken
    from the traversal context, not from `table(r)` of A [21], which is not a function
    when two tables contain the same Row value.  Appendix A is informative. -/
def phiA (t : Table) (row : List (Option Nat)) : Term :=
  if t.pk = [] then .bnode (.row (t.cols.zip row)) else .iri (pkIRI t row)

/-- Appendix A [44] ⟦r⟧row.  `pkGuard = false`: the first ("type") syntax, which drops
    literal triples for columns that are unary foreign keys (`c ∈ lexicals(r)`).
    `pkGuard = true`: the second ("set") syntax, which in addition drops reference
    triples whose columns are the primary key (`As ≠ R.PrimaryKey`). -/
def rowGraphA (pkGuard : Bool) (db : DB) (t : Table) (row : List (Option Nat)) : Graph :=
  let s := phiA t row
  [⟨s, rdfType, tableIRI t⟩] ++
  ((List.range t.cols.length).filterMap fun i =>
      if isUnaryFKCol t i then none else
      (cell row i).map fun v => ⟨s, litProp t i, natLit v⟩) ++
  (t.fks.flatMap fun fk =>
    if noNulls row fk.src && !(pkGuard && fk.src == t.pk) then
      match db[fk.tgt]? with
      | some t2 => t2.body.filterMap fun row2 =>
          if fkMatch row fk row2 then some ⟨s, refProp t fk, phiA t2 row2⟩ else none
      | none => []
    else [])

/-- Appendix A [41]/[42]: `{ triple | triple ∈ ⟦r⟧row | r ∈ body(t) }` (value reading). -/
def dmA (pkGuard : Bool) (db : DB) : Graph :=
  db.flatMap fun t => t.body.flatMap fun row => rowGraphA pkGuard db t row

/-- Appendix A [44] under the **occurrence reading** of "a BlankNode unique to r":
    one blank node per occurrence of a row (the same nodes as Appendix B), with the same
    `lexicals` and primary-key guards as `rowGraphA`. -/
def rowGraphAocc (pkGuard : Bool) (db : DB) (t : Table) (k : Nat) (row : List (Option Nat)) : Graph :=
  let s := rowNodeB t k row
  [⟨s, rdfType, tableIRI t⟩] ++
  ((List.range t.cols.length).filterMap fun i =>
      if isUnaryFKCol t i then none else
      (cell row i).map fun v => ⟨s, litProp t i, natLit v⟩) ++
  (t.fks.flatMap fun fk =>
    if noNulls row fk.src && !(pkGuard && fk.src == t.pk) then
      match db[fk.tgt]? with
      | some t2 => (withIdx t2.body).filterMap fun (k2, row2) =>
          if fkMatch row fk row2 then some ⟨s, refProp t fk, rowNodeB t2 k2 row2⟩ else none
      | none => []
    else [])

def dmAocc (pkGuard : Bool) (db : DB) : Graph :=
  db.flatMap fun t => (withIdx t.body).flatMap fun (k, row) => rowGraphAocc pkGuard db t k row

/-! ### DM-1: duplicate rows in a table without a primary key -/

/-- `CREATE TABLE "T" ("a" INT); INSERT INTO "T" VALUES (1); INSERT INTO "T" VALUES (1);` -/
def dbDup : DB := [⟨"T", ["a"], [], [], [[some 1], [some 1]]⟩]

theorem dup_S3_two_rows :
    (Triple.mk (.bnode (.occ "T" [some 1] 0)) rdfType (.iri "T")) ∈ dmS3 dbDup ∧
    (Triple.mk (.bnode (.occ "T" [some 1] 1)) rdfType (.iri "T")) ∈ dmS3 dbDup ∧
    (dedup (dmS3 dbDup)).length = 4 := by decide

theorem dup_A_one_row :
    (∀ x, Triple.mk x rdfType (.iri "T") ∈ dmA false dbDup → x = .bnode (.row [("a", some 1)])) ∧
    (dedup (dmA false dbDup)).length = 2 := by
  refine ⟨?_, by decide⟩
  intro x hx
  simp [dmA, dbDup, rowGraphA, phiA, tableIRI, ue, encChar, litProp, natLit,
    isUnaryFKCol, cell, colName, rdfType] at hx
  exact hx

/-- **DM-1, value reading.** On a table without primary key holding a duplicated row,
    §3 (and Appendix B) and Appendix A *under the value reading of r* give non-isomorphic
    graphs (4 vs 2 triples). -/
theorem dm_dup_value_reading_not_iso : ¬ Iso (dmS3 dbDup) (dmA false dbDup) :=
  not_iso_two_typed (c := .iri "T") rfl (by decide) dup_S3_two_rows.1 dup_S3_two_rows.2.1
    ⟨_, dup_A_one_row.1⟩

/-! ### DM-1b: equal rows in two different tables without primary keys -/

def dbTwin : DB := [⟨"T1", ["a"], [], [], [[some 1]]⟩, ⟨"T2", ["a"], [], [], [[some 1]]⟩]

theorem twin_A_shared_node :
    ∃ x, Triple.mk x rdfType (.iri "T1") ∈ dmA false dbTwin ∧
         Triple.mk x rdfType (.iri "T2") ∈ dmA false dbTwin :=
  ⟨.bnode (.row [("a", some 1)]), by decide, by decide⟩

theorem twin_S3_no_shared_node :
    ¬ ∃ x, Triple.mk x rdfType (.iri "T1") ∈ dmS3 dbTwin ∧
           Triple.mk x rdfType (.iri "T2") ∈ dmS3 dbTwin := by
  intro ⟨x, h1, h2⟩
  simp [dmS3, dbTwin, rowGraphB, rowNodeB, withIdx, tableIRI, ue, encChar, litProp, natLit,
    cell, colName, rdfType] at h1 h2
  rw [h1] at h2; simp at h2

/-- **DM-1b, value reading.** Appendix A under the value reading gives one blank node
    typed `<T1>` and `<T2>`; §3 gives two blank nodes.  Not isomorphic. -/
theorem dm_twin_value_reading_not_iso : ¬ Iso (dmA false dbTwin) (dmS3 dbTwin) :=
  fun h => twin_S3_no_shared_node (iso_double_typed h rfl rfl twin_A_shared_node)

/-- **DM-1, occurrence reading.** Under the occurrence reading Appendix A gives exactly
    the §3 graph on both DM-1 witnesses: the two readings of Appendix A diverge, and only
    the value reading disagrees with §3. -/
theorem dm_dup_occ_reading_agrees :
    dmAocc false dbDup = dmS3 dbDup ∧ dmAocc false dbTwin = dmS3 dbTwin := by decide

/-! ### DM-2: Appendix A drops literal triples of unary-FK columns, and reference triples
    whose columns are the primary key -/

/-- The §2.1 example: Addresses(ID PK) with row 18; People(ID PK, addr → Addresses(ID))
    with row (7, 18). -/
def dbPeople : DB :=
  [⟨"Addresses", ["ID"], [0], [], [[some 18]]⟩,
   ⟨"People", ["ID", "addr"], [0], [⟨[1], 0, [0]⟩], [[some 7, some 18]]⟩]

/-- The triple `<People/ID=7> <People#addr> 18 .` that §2.1 lists. -/
def addrTriple : Triple := ⟨.iri "People/ID=7", .iri "People#addr", natLit 18⟩

theorem people_S3_has_addr : addrTriple ∈ dmS3 dbPeople := by decide
theorem people_A_lacks_addr : addrTriple ∉ dmA false dbPeople ∧ addrTriple ∉ dmA true dbPeople := by
  decide

/-- **DM-2a.** §3 and Appendix A disagree on the paper's own running example. -/
theorem dm_people_not_iso : ¬ Iso (dmS3 dbPeople) (dmA false dbPeople) := fun h =>
  people_A_lacks_addr.1 (iso_ground_mem h people_S3_has_addr rfl rfl)

/-- A "hierarchical" table: People(ID PK) row 7; Student(ID PK, FK(ID) → People(ID)) row 7. -/
def dbStudent : DB :=
  [⟨"People", ["ID"], [0], [], [[some 7]]⟩,
   ⟨"Student", ["ID"], [0], [⟨[0], 0, [0]⟩], [[some 7]]⟩]

def studentRef : Triple := ⟨.iri "Student/ID=7", .iri "Student#ref-ID", .iri "People/ID=7"⟩

theorem student_S3_has_ref : studentRef ∈ dmS3 dbStudent := by decide
theorem student_Aset_lacks_ref : studentRef ∉ dmA true dbStudent := by decide

/-- **DM-2b.** The second syntax of Appendix A [44] drops the reference triple of a
    foreign key on the primary key; §3 and Appendix B.3.1 keep it. -/
theorem dm_student_not_iso : ¬ Iso (dmS3 dbStudent) (dmA true dbStudent) := fun h =>
  student_Aset_lacks_ref (iso_ground_mem h student_S3_has_ref rfl rfl)

/-- DM-2 does not depend on the reading of "unique to r": under the occurrence reading
    Appendix A also drops the triple (both syntaxes), and the FK-on-PK reference triple. -/
theorem dm2_occ_reading_too :
    addrTriple ∉ dmAocc false dbPeople ∧ addrTriple ∉ dmAocc true dbPeople ∧
    studentRef ∉ dmAocc true dbStudent ∧ studentRef ∈ dmAocc false dbStudent := by
  decide

/-! ### DM-3: literal and reference property IRIs collide -/

/-- T(ID PK, addr → U(ID), "ref-addr"); U(ID PK).  Row of T: (1, 5, 9); row of U: 5. -/
def dbClash : DB :=
  [⟨"U", ["ID"], [0], [], [[some 5]]⟩,
   ⟨"T", ["ID", "addr", "ref-addr"], [0], [⟨[1], 0, [0]⟩], [[some 1, some 5, some 9]]⟩]

def tClash : Table := ⟨"T", ["ID", "addr", "ref-addr"], [0], [⟨[1], 0, [0]⟩], [[some 1, some 5, some 9]]⟩

/-- **DM-3.** The literal property IRI of column `ref-addr` equals the reference property
    IRI of the foreign key on `addr` ('-' is in `iunreserved`, so percent-encoding leaves
    it), and the direct graph uses that one predicate for a literal and for a reference.
    §3 states no requirement that these IRIs be distinct: this is a vocabulary ambiguity,
    not a violation of a stated property, and no information is lost (literal vs IRI). -/
theorem dm_property_iri_clash :
    litProp tClash 2 = refProp tClash ⟨[1], 0, [0]⟩ ∧
    Triple.mk (.iri "T/ID=1") (.iri "T#ref-addr") (natLit 9) ∈ dmS3 dbClash ∧
    Triple.mk (.iri "T/ID=1") (.iri "T#ref-addr") (.iri "U/ID=5") ∈ dmS3 dbClash := by
  decide

/-- Positive check: on a database whose tables all have primary keys, no FK column, no
    duplicate rows, §3 and Appendix A agree (here: the Addresses table alone). -/
theorem dm_agree_simple :
    dmS3 [⟨"Addresses", ["ID", "city"], [0], [], [[some 18, some 3]]⟩] =
    dmA true [⟨"Addresses", ["ID", "city"], [0], [], [[some 18, some 3]]⟩] := by decide

/-! ## Part 3. RDFC-1.0: tied N-degree hashes for non-automorphic blank nodes

  Witness (w3c/rdf-canon issue #233, minimal form by P.-A. Champin, 2026-11-01):
      _:n0 <x:p> _:n1 _:n2 .
      _:n1 <x:p> _:n0 _:n3 .
      _:n2 <x:p> _:n3 .

  Modelling: hashes are modelled by their *inputs*; we assume only that the hash function
  is a function (equal inputs give equal hashes), never anything about collisions.
  "Sort nquads in Unicode code point order" then hash (§4.6.3) depends only on the multiset
  of serialized lines, which we compare as multisets.  Hash Related Blank Node (§4.7.3)
  reads exactly: position, predicate (if position is not g), and an identifier or the
  first-degree hash of the related node; we keep these as structured records.
  Hash N-Degree Quads (§4.8.3) reads the dataset only through the mention sets, the first
  degree hashes and the related records; we prove that the swap σ = (n0 n1), fixing n2 and
  n3, preserves all of these, so §4.8.3 returns equal hashes for n0 and n1 (this last
  inference is argued, not mechanised: §4.8.3 itself is not transcribed).  We also prove
  that σ does NOT preserve n2's related records, so the invariance is specific to the
  nodes §4.8.3 actually hashes. -/

inductive QT where
  | iri (s : String)
  | bn (n : Nat)
  deriving DecidableEq, Repr

structure Quad where
  s : QT
  p : String
  o : QT
  g : Option QT
  deriving DecidableEq, Repr

def dsC : List Quad :=
  [⟨.bn 0, "x:p", .bn 1, some (.bn 2)⟩,
   ⟨.bn 1, "x:p", .bn 0, some (.bn 3)⟩,
   ⟨.bn 2, "x:p", .bn 3, none⟩]

def Quad.comps (q : Quad) : List QT := [q.s, q.o] ++ (match q.g with | some g => [g] | none => [])

def mentions (b : Nat) (q : Quad) : Bool := q.comps.contains (.bn b)

/-- §4.6.3 serialization terms: the reference node becomes `_:a`, every other blank node `_:z`. -/
inductive ST where
  | iri (s : String)
  | a
  | z
  deriving DecidableEq, Repr

def serT (b : Nat) : QT → ST
  | .iri s => .iri s
  | .bn n => if n = b then .a else .z

def fdLines (D : List Quad) (b : Nat) : List (ST × String × ST × Option ST) :=
  (D.filter (mentions b)).map fun q => (serT b q.s, q.p, serT b q.o, q.g.map (serT b))

def sameMultiset {α : Type} [DecidableEq α] (l1 l2 : List α) : Bool :=
  l1.length == l2.length && (l1 ++ l2).all (fun x => l1.count x == l2.count x)

/-- §4.7.3 inputs, as (position, predicate if position ≠ g, related node). -/
inductive Pos where
  | s | o | g
  deriving DecidableEq, Repr

def relRecs (D : List Quad) (b : Nat) : List (Pos × Option String × Nat) :=
  (D.filter (mentions b)).flatMap fun q =>
    (match q.s with | .bn n => if n = b then [] else [(Pos.s, some q.p, n)] | _ => []) ++
    (match q.o with | .bn n => if n = b then [] else [(Pos.o, some q.p, n)] | _ => []) ++
    (match q.g with | some (.bn n) => if n = b then [] else [(Pos.g, none, n)] | _ => [])

def sigma (n : Nat) : Nat := if n = 0 then 1 else if n = 1 then 0 else n

/-- n2 and n3 have first-degree hash inputs that differ from each other and from n0/n1's:
    they get canonical identifiers in step 4 of §4.4.3; n0 and n1 share a first-degree
    hash input and go to step 5. -/
theorem canon_first_degree :
    sameMultiset (fdLines dsC 0) (fdLines dsC 1) = true ∧
    sameMultiset (fdLines dsC 2) (fdLines dsC 3) = false ∧
    sameMultiset (fdLines dsC 0) (fdLines dsC 2) = false ∧
    sameMultiset (fdLines dsC 0) (fdLines dsC 3) = false := by decide

/-- σ preserves every input Hash N-Degree Quads reads.  §4.8.3 is only ever run on, and
    only recurses into, blank nodes without a canonical identifier, here n0 and n1
    (n2 and n3 were issued c14n identifiers in step 4, so in §4.7.3 they contribute only
    that identifier, which σ fixes).  For b ∈ {n0, n1}: the first degree lines of σ b equal
    those of b (as a multiset), and the related records of σ b are the σ-image of those
    of b.  (σ is *not* an automorphism of the related records of n2: n2 sees n0 as subject
    and n1 as object; those records are never hashed.) -/
theorem canon_sigma_hash_invariant :
    [0, 1].all (fun b =>
      sameMultiset (fdLines dsC (sigma b)) (fdLines dsC b) &&
      sameMultiset (relRecs dsC (sigma b)) ((relRecs dsC b).map fun (p, x, n) => (p, x, sigma n)))
    = true := by decide

theorem canon_sigma_not_global :
    sameMultiset (relRecs dsC 2) ((relRecs dsC 2).map fun (p, x, n) => (p, x, sigma n)) = false := by
  decide

def relabel (f : Nat → Nat) (D : List Quad) : List Quad :=
  let r : QT → QT := fun | .bn n => .bn (f n) | x => x
  D.map fun q => ⟨r q.s, q.p, r q.o, q.g.map r⟩

def sameSet (D E : List Quad) : Bool := D.all (E.contains ·) && E.all (D.contains ·)

/-- All 24 permutations of {0,1,2,3}, as value lists. -/
def perms4 : List (List Nat) :=
  [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],
   [1,0,2,3],[1,0,3,2],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],
   [2,0,1,3],[2,0,3,1],[2,1,0,3],[2,1,3,0],[2,3,0,1],[2,3,1,0],
   [3,0,1,2],[3,0,2,1],[3,1,0,2],[3,1,2,0],[3,2,0,1],[3,2,1,0]]

def permF (π : List Nat) (n : Nat) : Nat := π[n]?.getD n

/-- n0 and n1 are not automorphic: no permutation of the four blank nodes that maps
    n0 to n1 maps the dataset onto itself.  (The only automorphism is the identity.) -/
theorem canon_not_automorphic :
    perms4.all (fun π => permF π 0 != 1 || !sameSet (relabel (permF π) dsC) dsC) = true ∧
    (perms4.filter (fun π => sameSet (relabel (permF π) dsC) dsC)) = [[0,1,2,3]] := by
  decide

/-- Output labelling: n2,n3 get c14n0/c14n1 in some order fixed by their (distinct)
    first-degree hashes (`flip`); the tie between n0 and n1 in step 5.4 is broken either way
    (`tie`). -/
def outLabel (flip tie : Bool) (n : Nat) : Nat :=
  match n with
  | 0 => if tie then 3 else 2
  | 1 => if tie then 2 else 3
  | 2 => if flip then 1 else 0
  | _ => if flip then 0 else 1

/-- **RDFC-1 (partial).** Whatever order n2 and n3 take, the two possible labellings of
    the tied pair n0, n1 are different datasets.  This does NOT by itself show that
    RDFC-1.0 reaches both labellings: that step (equal N-degree hashes, tie broken by input
    order in §4.4.3 step 5.4) is argued in prose and reported in w3c/rdf-canon#233, not
    proved here. -/
theorem canon_tie_two_outputs :
    [false, true].all (fun flip =>
      !sameSet (relabel (outLabel flip false) dsC) (relabel (outLabel flip true) dsC)) = true := by
  decide

/-!
## Headline theorems

* `iso_refl`, `iso_trans` : RDF 1.1 graph isomorphism (§3.6, transcribed) is reflexive and
  transitive.
* `lang_term_equality_split`, `lang_lowercasing_not_iso` : RDF 1.1 §3.3: the permitted
  lower-casing of language tags changes the number of triples (2 vs 1) and the
  isomorphism class of the graph read from one document.
* `lang_rdf12_repair` : under RDF 1.2 term equality the two literals are equal.
* `dm_dup_value_reading_not_iso`, `dm_twin_value_reading_not_iso` : normative §3 vs
  informative App. A read with "unique to r" = unique to the row value.
* `dm_dup_occ_reading_agrees` : under the occurrence reading App. A equals §3 on the same
  witnesses (the two readings of App. A diverge).
* `dm_people_not_iso`, `dm_student_not_iso`, `dm2_occ_reading_too` : informative App. A
  [18]/[44] drops the FK-column literal triple (both syntaxes) and, second syntax, the
  FK-on-PK reference triple, under either reading; normative §3 keeps them.
* `dm_property_iri_clash` : literal and reference property IRIs coincide (no stated
  requirement is violated).
* `dm_agree_simple` : §3 and App. A agree on a single-table database with PK, no FK.
* `canon_first_degree`, `canon_sigma_hash_invariant`, `canon_sigma_not_global`,
  `canon_not_automorphic`, `canon_tie_two_outputs` : RDFC-1.0 witness structure only:
  non-automorphic n0, n1 with equal first-degree inputs and σ-compatible related records,
  and two different labellings of the tie.  §4.8.3 not transcribed (see header).
-/

end Owl2Verify.SemWeb.RdfModel
