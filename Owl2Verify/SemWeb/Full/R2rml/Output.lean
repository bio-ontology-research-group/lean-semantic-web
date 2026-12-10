import Owl2Verify.SemWeb.Full.R2rml.Mapping

/-!
  Owl2Verify.SemWeb.Full.R2rml.Output

  R2RML translation, part 3 of 5: §8 child, parent and joint SQL queries; §9 target graphs;
  §11 the output dataset and §11.1 the generated RDF triples of a triples map (the
  algorithm, as a total function); §4 / §4.3 processors, data errors and data validators;
  conformance conditions (MUST / SHOULD) on an abstract mapping.
-/

namespace Owl2Verify.SemWeb.Full.R2rml

variable {V : Type}

/-! ## §8 Referencing object maps: child, parent and joint SQL queries -/

/-- §8 "The child query of a referencing object map is the effective SQL query of the logical
    table of the term map containing the referencing object map."  (Read as: of the triples
    map containing it; see Observations.) -/
def childQuery (tmap : TriplesMap) : SqlQuery := tmap.logicalTable.effectiveSqlQuery

/-- §8 "The parent query of a referencing object map is the effective SQL query of the logical
    table of its parent triples map." -/
def parentQuery (m : Mapping) (r : RefObjectMap) : Option SqlQuery :=
  (m.find? r.parentTriplesMap).map (·.logicalTable.effectiveSqlQuery)

/-- §8 "The joint SQL query of a referencing object map is: If the referencing object map has
    no join condition: `SELECT * FROM ({child-query}) AS tmp`; If the referencing object map
    has at least one join condition: `SELECT * FROM ({child-query}) AS child,
    ({parent-query}) AS parent WHERE child.{child-column1}=parent.{parent-column1} AND ...`"
    The join conditions are taken in list order ("The order of the join conditions is chosen
    arbitrarily"). -/
def jointSqlQuery (child parent : SqlQuery) (r : RefObjectMap) : SqlQuery :=
  if r.joinConditions = [] then .selectFromTmp child
  else .joint child parent (r.joinConditions.map fun j => (j.child, j.parent))

/-! ## §11 Output: data structures -/

/-- Two readings of §11.1 where the text cannot be transcribed as intended (Observations O1,
    O2 in the coverage file).
    * `classDefaultGraph`: the class-triple step says target graph "rr:defaultgraph"
      (lower-case g), while "Add triples" tests for "rr:defaultGraph".
    * `parentRowIsChildRow`: with no join condition the joint query is
      `SELECT * FROM ({child-query}) AS tmp`, which has only the child's n columns, so
      "all but the first n columns of row" is an empty row.  `false` = literal text;
      `true` = use the child row as the parent row (what the §8 example requires). -/
structure Reading where
  classDefaultGraph : String
  parentRowIsChildRow : Bool
  deriving DecidableEq, Repr

/-- The text exactly as written. -/
def Reading.literal : Reading := ⟨rr "defaultgraph", false⟩
/-- The reading the examples of the specification require. -/
def Reading.intended : Reading := ⟨rr "defaultGraph", true⟩

/-- State of output generation: the (partial) output dataset, the data errors raised (§4.3),
    and results the specification leaves undefined. -/
structure Out where
  ds : Dataset
  errors : List DataError
  undefined : List Undef
  deriving Repr

def Out.empty : Out := ⟨Dataset.empty, [], []⟩

def Out.noteGen (o : Out) : Gen → Out
  | .dataError e => { o with errors := o.errors ++ [e] }
  | .undefined u => { o with undefined := o.undefined ++ [u] }
  | _ => o

/-- §11.1 "add the triple to the default graph" if the target set includes rr:defaultGraph;
    "For each IRI in the set of target graphs that is not equal to rr:defaultGraph, add the
    triple to a named graph of that name in the output dataset. If the output dataset does not
    contain a named graph with that IRI, create it first." -/
def addToTargets (ds : Dataset) (t : Triple) : List Term → Dataset
  | [] => ds
  | .iri g :: rest =>
    addToTargets (if g = rr "defaultGraph" then ds.addDefault t else ds.addToNamed g t) t rest
  | _ :: rest => addToTargets ds t rest

def genTerms : List Gen → List Term
  | [] => []
  | .term t :: rest => t :: genTerms rest
  | _ :: rest => genTerms rest

/-- §11.1 "“Add triples to the output dataset” is a process that takes the following inputs:
    Subject, an IRI or blank node or empty; Predicate, an IRI or empty; Object, an RDF term or
    empty; Target graphs, a set of zero or more IRIs.  Execute the following steps: If Subject,
    Predicate or Object is empty, then abort these steps.  Otherwise, generate an RDF triple
    <Subject, Predicate, Object> [and add it to the target graphs]."
    Data errors and undefined results among the inputs are recorded (§4.3, §4 data
    validator) and abort the step, as no RDF term exists to add.  Inputs of the wrong kind
    (a literal subject, a non-IRI predicate or target graph) can only arise from a mapping
    that violates a MUST; they are recorded as undefined and skipped. -/
def addTriples (o : Out) (s p obj : Gen) (targets : List Gen) : Out :=
  let o := ([s, p, obj] ++ targets).foldl Out.noteGen o
  match s, p, obj with
  | .term st, .term pt, .term ot =>
    if (st.isIRI || st.isBNode) && pt.isIRI then
      let tg := genTerms targets
      let o := if tg.all Term.isIRI then o
        else { o with undefined := o.undefined ++ [.notATerm "target graph is not an IRI"] }
      { o with ds := addToTargets o.ds ⟨st, pt, ot⟩ tg }
    else { o with undefined := o.undefined ++ [.notATerm "subject or predicate of wrong kind"] }
  | _, _, _ => o

/-! ## §11.1 The generated RDF triples of a triples map -/

section Algorithm
variable (E : TermEnv V) (conn : SqlConnection V) (rd : Reading) (m : Mapping)

def gen (pos : Position) (tm : TermMap) (row : Row V) : Gen := generatedRdfTerm E pos tm row

def defaultGraphTarget : Gen := .term (.iri (rr "defaultGraph"))

/-- §11.1 inner loop, "For each predicate-object map of the triples map, apply the following
    steps: Let predicates be ...; Let objects be ... (but not referencing object maps); Let
    pogm be the set of graph maps of the predicate-object map; Let predicate-object_graphs be
    ...; For each possible combination <predicate, object> ... add triples ... Target graphs:
    If sgm and pogm are empty: rr:defaultGraph; otherwise: union of subject_graphs and
    predicate-object_graphs". -/
def pomStep (sm : SubjectMap) (subject : Gen) (subjectGraphs : List Gen) (row : Row V)
    (o : Out) (pom : PredicateObjectMap) : Out :=
  let predicates := pom.predicateMaps.map (gen E .predicate · row)
  let objects := pom.objectMaps.filterMap fun
    | .objectMap tm => some (gen E .object tm row)
    | .refObjectMap _ => none
  let pogm := pom.graphMaps
  let poGraphs := pogm.map (gen E .graph · row)
  let targets := if sm.graphMaps = [] ∧ pogm = [] then [defaultGraphTarget]
    else subjectGraphs ++ poGraphs
  predicates.foldl (fun o p => objects.foldl (fun o ob => addTriples o subject p ob targets) o) o

/-- §11.1 "For each logical table row row in rows, apply the following steps: Let subject be
    the generated RDF term that results from applying sm to row; Let subject_graphs be the set
    of the generated RDF terms that result from applying each term map in sgm to row; For each
    class in classes, add triples to the output dataset as follows: Subject: subject;
    Predicate: rdf:type; Object: class; Target graphs: If sgm is empty: rr:defaultgraph;
    otherwise: subject_graphs; For each predicate-object map of the triples map, ..." -/
def rowStep (tmap : TriplesMap) (o : Out) (row : Row V) : Out :=
  let sm := tmap.subjectMap
  let subject := gen E .subject sm.tm row
  let subjectGraphs := sm.graphMaps.map (gen E .graph · row)
  let classTargets : List Gen :=
    if sm.graphMaps = [] then [.term (.iri rd.classDefaultGraph)] else subjectGraphs
  let o := sm.classes.foldl
    (fun o c => addTriples o subject (.term (.iri rdfType)) (.term (.iri c)) classTargets) o
  tmap.predicateObjectMaps.foldl (pomStep E sm subject subjectGraphs row) o

/-- §11.1 "Let parent_row be the logical table row derived by taking all but the first n
    columns of row" (literal), or the child row when there is no join condition (intended
    reading, see `Reading`). -/
def parentRowOf (r : RefObjectMap) (n : Nat) (row : Row V) : Row V :=
  if rd.parentRowIsChildRow ∧ r.joinConditions = [] then row.take n else row.drop n

/-- One row of the joint SQL query result in §11.1 (see `romStep`). -/
def romRowStep (sm psm : SubjectMap) (pom : PredicateObjectMap) (r : RefObjectMap) (n : Nat)
    (o : Out) (row : Row V) : Out :=
  let childRow := row.take n
  let parentRow := parentRowOf rd r n row
  let subject := gen E .subject sm.tm childRow
  let predicates := pom.predicateMaps.map (gen E .predicate · childRow)
  let object := gen E .subject psm.tm parentRow
  let subjectGraphs := sm.graphMaps.map (gen E .graph · childRow)
  let poGraphs := pom.graphMaps.map (gen E .graph · childRow)
  let targets := if sm.graphMaps = [] ∧ pom.graphMaps = [] then [defaultGraphTarget]
    else subjectGraphs ++ poGraphs
  predicates.foldl (fun o p => addTriples o subject p object targets) o

/-- §11.1 "For each referencing object map of a predicate-object map of the triples map, apply
    the following steps: Let psm be the subject map of the parent triples map of the
    referencing object map; Let pogm be the set of graph maps of the predicate-object map; Let
    n be the number of columns in the logical table of the triples map; Let rows be the result
    of evaluating the joint SQL query of the referencing object map; For each row in rows,
    apply the following steps: Let child_row be the logical table row derived by taking the
    first n columns of row; Let parent_row be the logical table row derived by taking all but
    the first n columns of row; Let subject be ... sm to child_row; Let predicates be ... to
    child_row; Let object be ... psm to parent_row; Let subject_graphs be ... sgm to
    child_row; Let predicate-object_graphs be ... pogm to child_row; For each predicate in
    predicates, add triples ... Target graphs: If neither sgm nor pogm has any graph maps:
    rr:defaultGraph; otherwise: union of subject_graphs and predicate-object_graphs". -/
def romStep (tmap : TriplesMap) (n : Nat) (o : Out) (pom : PredicateObjectMap)
    (r : RefObjectMap) : Out :=
  match m.find? r.parentTriplesMap with
  | none => { o with undefined := o.undefined ++ [.notATerm "parent triples map not found"] }
  | some ptm =>
    match conn.exec (jointSqlQuery (childQuery tmap) ptm.logicalTable.effectiveSqlQuery r) with
    | .error msg => { o with undefined := o.undefined ++ [.sql msg] }
    | .ok rs => rs.toRows.foldl (romRowStep E rd tmap.subjectMap ptm.subjectMap pom r n) o

/-- The referencing object maps of the predicate-object maps of a triples map, each with its
    predicate-object map. -/
def refObjectMaps (tmap : TriplesMap) : List (PredicateObjectMap × RefObjectMap) :=
  tmap.predicateObjectMaps.flatMap fun pom =>
    pom.objectMaps.filterMap fun
      | .refObjectMap r => some (pom, r)
      | .objectMap _ => none

/-- §11.1 "The generated RDF triples are determined by the following algorithm. Let sm be the
    subject map of the triples map; Let rows be the result of evaluating the effective SQL
    query of the triples map's logical table using the SQL connection; Let classes be the
    class IRIs of sm; Let sgm be the set of graph maps of sm; For each logical table row ...;
    For each referencing object map ...". -/
def generatedTriples (tmap : TriplesMap) (o : Out) : Out :=
  match conn.exec tmap.logicalTable.effectiveSqlQuery with
  | .error msg => { o with undefined := o.undefined ++ [.sql msg] }
  | .ok rs =>
    let o := rs.toRows.foldl (rowStep E rd tmap) o
    (refObjectMaps tmap).foldl (fun o x => romStep E conn rd m tmap rs.columns.length o x.1 x.2) o

/-- §11 "The output dataset of an R2RML mapping is an RDF dataset that contains the generated
    RDF triples for each of the triples maps of the R2RML mapping. The output dataset MUST NOT
    contain any other RDF triples or named graphs besides these."  This is the full run:
    partial dataset (triples whose terms are free of data errors), errors, undefined
    results. -/
def generate : Out := m.triplesMaps.foldl (fun o tmap => generatedTriples E conn rd m tmap o) Out.empty

/-- §4.3 "an R2RML processor MUST abort any operation that requires inspecting or returning an
    RDF term whose generation would give rise to a data error, and report an error".  The
    output dataset is returned only if no data error (and nothing undefined) occurred;
    `(generate ...).ds` is the "partial access" a processor MAY provide. -/
def outputDataset : Except (List DataError × List Undef) Dataset :=
  let o := generate E conn rd m
  if o.errors = [] ∧ o.undefined = [] then .ok o.ds else .error (o.errors, o.undefined)

/-- §4 "An R2RML data validator is a system that takes as its input an R2RML mapping, a base
    IRI, and a SQL connection to an input database, and checks for the presence of data
    errors. ... a data validator MUST report any data errors that are raised in the process of
    generating the output dataset." -/
def dataValidator : List DataError := (generate E conn rd m).errors

end Algorithm

/-! ### §11 "RDF datasets may contain empty named graphs. R2RML cannot generate such output
    datasets." (proved) -/

theorem addToNamed_noEmpty (d : Dataset) (n : String) (t : Triple) (h : d.NoEmptyNamed) :
    (d.addToNamed n t).NoEmptyNamed :=
  addNamed_noEmpty d.named n t h

theorem addToTargets_noEmpty (t : Triple) : ∀ (tg : List Term) (d : Dataset),
    d.NoEmptyNamed → (addToTargets d t tg).NoEmptyNamed
  | [], _, h => h
  | .iri g :: rest, d, h => by
    simp only [addToTargets]
    apply addToTargets_noEmpty t rest
    by_cases hg : g = rr "defaultGraph"
    · simp only [hg, ite_true]; exact h
    · simp only [hg, ite_false]; exact addToNamed_noEmpty d g t h
  | .bnode _ :: rest, d, h => addToTargets_noEmpty t rest d h
  | .plain _ _ :: rest, d, h => addToTargets_noEmpty t rest d h
  | .typed _ _ :: rest, d, h => addToTargets_noEmpty t rest d h

def Out.Inv (o : Out) : Prop := o.ds.NoEmptyNamed

theorem noteGen_ds (o : Out) (g : Gen) : (o.noteGen g).ds = o.ds := by
  cases g <;> rfl

theorem foldl_noteGen_ds (l : List Gen) : ∀ o : Out, (l.foldl Out.noteGen o).ds = o.ds := by
  induction l with
  | nil => intro o; rfl
  | cons g gs ih => intro o; simp only [List.foldl]; rw [ih, noteGen_ds]

theorem addTriples_inv (o : Out) (s p obj : Gen) (tg : List Gen) (h : o.Inv) :
    (addTriples o s p obj tg).Inv := by
  have h0 : (([s, p, obj] ++ tg).foldl Out.noteGen o).Inv := by
    unfold Out.Inv; rw [foldl_noteGen_ds]; exact h
  unfold addTriples
  split
  · split
    · apply addToTargets_noEmpty
      split
      · exact h0
      · exact h0
    · exact h0
  · exact h0

theorem foldl_inv {α : Type} (f : Out → α → Out) (hf : ∀ o a, o.Inv → (f o a).Inv) :
    ∀ (l : List α) (o : Out), o.Inv → (l.foldl f o).Inv
  | [], _, h => h
  | a :: as, o, h => foldl_inv f hf as (f o a) (hf o a h)

section Proofs
variable (E : TermEnv V) (conn : SqlConnection V) (rd : Reading) (m : Mapping)

theorem pomStep_inv (sm : SubjectMap) (subject : Gen) (sg : List Gen) (row : Row V) (o : Out)
    (pom : PredicateObjectMap) (h : o.Inv) : (pomStep E sm subject sg row o pom).Inv := by
  unfold pomStep
  exact foldl_inv _ (fun o _ ho => foldl_inv _ (fun o _ ho => addTriples_inv _ _ _ _ _ ho) _ _ ho)
    _ _ h

theorem rowStep_inv (tmap : TriplesMap) (o : Out) (row : Row V) (h : o.Inv) :
    (rowStep E rd tmap o row).Inv := by
  unfold rowStep
  exact foldl_inv _ (fun o a ho => pomStep_inv E _ _ _ _ o a ho) _ _
    (foldl_inv _ (fun o _ ho => addTriples_inv _ _ _ _ _ ho) _ _ h)

theorem romRowStep_inv (sm psm : SubjectMap) (pom : PredicateObjectMap) (r : RefObjectMap)
    (n : Nat) (o : Out) (row : Row V) (h : o.Inv) : (romRowStep E rd sm psm pom r n o row).Inv := by
  unfold romRowStep
  exact foldl_inv _ (fun o _ ho => addTriples_inv _ _ _ _ _ ho) _ _ h

theorem romStep_inv (tmap : TriplesMap) (n : Nat) (o : Out)
    (pom : PredicateObjectMap) (r : RefObjectMap) (h : o.Inv) :
    (romStep E conn rd m tmap n o pom r).Inv := by
  unfold romStep
  split
  · exact h
  · split
    · exact h
    · exact foldl_inv _ (fun o a ho => romRowStep_inv E rd _ _ _ _ _ o a ho) _ _ h

theorem generatedTriples_inv (tmap : TriplesMap) (o : Out) (h : o.Inv) :
    (generatedTriples E conn rd m tmap o).Inv := by
  unfold generatedTriples
  split
  · exact h
  · exact foldl_inv _ (fun o a ho => romStep_inv E conn rd m tmap _ o a.1 a.2 ho) _ _
      (foldl_inv _ (fun o a ho => rowStep_inv E rd tmap o a ho) _ _ h)

/-- §11 "RDF datasets may contain empty named graphs. R2RML cannot generate such output
    datasets." -/
theorem output_no_empty_named_graph : (generate E conn rd m).ds.NoEmptyNamed := by
  unfold generate
  exact foldl_inv _ (fun o a ho => generatedTriples_inv E conn rd m a o ho) _ _
    (by intro p hp; simp [Out.empty, Dataset.empty] at hp)

end Proofs

/-! ## Conformance of an abstract mapping (MUST and SHOULD clauses of §4–§9) -/

section Conformance
variable (E : TermEnv V) (conn : SqlConnection V)

/-- Columns of a logical table, from the result of its effective SQL query. -/
def tableColumns (lt : LogicalTable) : Option (List String) :=
  match conn.exec lt.effectiveSqlQuery with
  | .ok rs => some rs.columns
  | .error _ => none

def hasColumn (cols : List String) (c : String) : Bool := cols.any (identEq E.idents c)

/-- MUST clauses on a single term map at position `pos` whose logical table has columns
    `cols`.  Each violation is reported with its section. -/
def checkTermMap (pos : Position) (cols : List String) (tm : TermMap) : List String :=
  let S := E.syntaxEnv
  -- §7.1 constant value kinds
  (match tm.value with
   | .constant t =>
     if pos = .object then (if t.isIRI || t.isLiteral then [] else ["§7.1 object constant not IRI or literal"])
     else (if t.isIRI then [] else ["§7.1 constant of subject/predicate/graph map not an IRI"])
   -- §7.2 "The value of the rr:column property MUST be a valid column name."
   | .column c => if isValidIdent E.idents c then [] else ["§7.2 invalid column name " ++ c]
   -- §7.3 "The value of the rr:template property MUST be a valid string template."
   | .template t => if isValidTemplate E.idents t then [] else ["§7.3 invalid template " ++ t]) ++
  -- §6 "The referenced columns of all term maps of a triples map ... MUST be column names
  -- that exist in the term map's logical table."
  ((tm.referencedColumns.filter (fun c => !hasColumn E cols c)).map
    (fun c => "§6 referenced column does not exist: " ++ c)) ++
  -- §7.4 "The value MUST be an IRI and MUST be one of the following options"
  (match tm.termTypeOf pos with
   | some (.error t) => ["§7.4 rr:termType value not a term type: " ++ t]
   | some (.ok tt) =>
     if tm.termType.isSome && !(allowedTermTypes pos).contains tt
     then ["§7.4 term type not allowed at this position"] else []
   | none => []) ++
  -- §7.5 "If present, its value MUST be a valid language tag."
  (match tm.language with
   | some l =>
     (if S.isLanguageTag l then [] else ["§7.5 invalid language tag " ++ l]) ++
     -- derived: only term maps with term type rr:Literal have a specified language tag
     (if tm.hasTermType pos .Literal then [] else ["§7.5 (derived) rr:language on a non-literal term map"])
   | none => []) ++
  -- §7.6 "Its value MUST be an IRI."; "A term map that is not a datatypeable term map MUST
  -- NOT have an rr:datatype property."
  (match tm.datatype with
   | some d =>
     (if S.isValidIRI d then [] else ["§7.6 rr:datatype not an IRI"]) ++
     (if tm.isDatatypeable pos then [] else ["§7.6 rr:datatype on a non-datatypeable term map"])
   | none => []) ++
  -- §7.7 inverse expressions: column-valued or template-valued only; references valid,
  -- existing columns
  (match tm.inverseExpression with
   | some e =>
     (if tm.isConstant then ["§7.7 inverse expression on a constant-valued term map"] else []) ++
     (match inverseColumnRefs e with
      | none => ["§7.7 inverse expression is not a valid string template"]
      | some cs =>
        (cs.filter (fun c => !isValidIdent E.idents c)).map (fun c => "§7.7 invalid column name " ++ c) ++
        (cs.filter (fun c => !hasColumn E cols c)).map (fun c => "§7.7 column reference does not exist: " ++ c))
   | none => [])

/-- MUST clauses on a logical table (§5.1, §5.2). -/
def checkLogicalTable (lt : LogicalTable) : List String :=
  match lt with
  | .baseTableOrView n =>
    (if (parseSchemaQualified E.idents n).isSome then [] else ["§5.1 invalid schema-qualified name " ++ n]) ++
    (if (tableColumns conn lt).isSome then [] else ["§5.1 table or view does not exist: " ++ n])
  | .r2rmlView _ vs =>
    (match conn.exec lt.effectiveSqlQuery with
     | .error _ => ["§5.2 SQL query not valid to execute over the SQL connection"]
     | .ok rs => if noDuplicateColumns E.idents rs.columns then []
        else ["§5.2 query result has duplicate column names"]) ++
    ((vs.filter (fun v => !E.syntaxEnv.isValidIRI v)).map (fun v => "§5.2 sqlVersion not an IRI: " ++ v))

/-- MUST clauses of §6, §6.2, §6.3, §8, §9 on one triples map. -/
def checkTriplesMap (m : Mapping) (tmap : TriplesMap) : List String :=
  let cols := (tableColumns conn tmap.logicalTable).getD []
  let sm := tmap.subjectMap
  checkLogicalTable E conn tmap.logicalTable ++
  checkTermMap E .subject cols sm.tm ++
  -- §6.2 "The values of the rr:class property MUST be IRIs."
  ((sm.classes.filter (fun c => !E.syntaxEnv.isValidIRI c)).map (fun c => "§6.2 class not an IRI: " ++ c)) ++
  sm.graphMaps.flatMap (checkTermMap E .graph cols) ++
  tmap.predicateObjectMaps.flatMap fun pom =>
    (if pom.predicateMaps = [] then ["§6.3 predicate-object map without predicate map"] else []) ++
    (if pom.objectMaps = [] then ["§6.3 predicate-object map without object map"] else []) ++
    pom.predicateMaps.flatMap (checkTermMap E .predicate cols) ++
    pom.graphMaps.flatMap (checkTermMap E .graph cols) ++
    pom.objectMaps.flatMap fun
      | .objectMap tm => checkTermMap E .object cols tm
      | .refObjectMap r =>
        match m.find? r.parentTriplesMap with
        | none => ["§8 rr:parentTriplesMap value is not a triples map"]
        | some ptm =>
          let pcols := (tableColumns conn ptm.logicalTable).getD []
          (r.joinConditions.flatMap fun j =>
            (if hasColumn E cols j.child then [] else ["§8 child column does not exist: " ++ j.child]) ++
            (if hasColumn E pcols j.parent then [] else ["§8 parent column does not exist: " ++ j.parent])) ++
          -- §8 "If the child query and parent query of a referencing object map are not
          -- identical, then the referencing object map MUST have at least one join condition."
          (if (childQuery tmap).render ≠ ptm.logicalTable.effectiveSqlQuery.render ∧ r.joinConditions = []
           then ["§8 child and parent queries differ but no join condition"] else [])

/-- All MUST clauses on an abstract mapping, checked against a SQL connection (column
    existence needs the database schema).  §4: "a structure that consists of one or more
    triples maps". -/
def checkMapping (m : Mapping) : List String :=
  (if m.triplesMaps = [] then ["§4 mapping has no triples map"] else []) ++
  m.triplesMaps.flatMap (checkTriplesMap E conn m)

/-- SHOULD clauses that can be checked on an abstract mapping: §7.3 "There SHOULD be at least
    one pair of unescaped curly braces"; §4 base IRI SHOULD NOT contain ? or # and SHOULD
    end in /. -/
def shouldWarnings (m : Mapping) : List String :=
  (if baseIRIShould E.baseIRI then [] else ["§4 base IRI should not contain ?/# and should end in /"]) ++
  m.triplesMaps.flatMap fun tmap =>
    let tms := tmap.subjectMap.tm :: tmap.subjectMap.graphMaps ++
      tmap.predicateObjectMaps.flatMap (fun pom => pom.predicateMaps ++ pom.graphMaps ++
        pom.objectMaps.filterMap (fun | .objectMap tm => some tm | _ => none))
    tms.filterMap fun tm => match tm.value with
      | .template t => if templateHasBraces t then none else some ("§7.3 template without braces: " ++ t)
      | _ => none

end Conformance

end Owl2Verify.SemWeb.Full.R2rml
