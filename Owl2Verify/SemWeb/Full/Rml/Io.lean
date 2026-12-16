import Owl2Verify.SemWeb.Full.Rml.Graph
import Owl2Verify.SemWeb.Full.Rml.Toy

/-!
  Owl2Verify.SemWeb.Full.Rml.Io

  Part 9: RML-IO (Draft Community Group Report 16 March 2026).  The data structures (`Source`,
  `LogicalSource`, `Target`, `LogicalTarget`, ...) are in `Syntax.lean`, routing of triples to
  targets (§6, §8) in `Output.lean`, reading in `Graph.lean`.  This file adds the defaults and
  conditions of §3–§4 and checks the worked examples of §5–§8.
-/

namespace Owl2Verify.SemWeb.Full.Rml

/-! ## §3.1 Defining logical sources -/

/-- The kinds of data source §3.1 names. -/
inductive SourceKind where
  | relationalDatabase | csv | tsv | xml | json | jsonl | other
  deriving DecidableEq, Repr

/-- §3.1 "By default rml:SQL2008Query for databases, rml:CSV for CSV and TSV data sources. XPath
    for XML and JSONPath for JSON and JSONL data sources." -/
def defaultRefFormulation : SourceKind → Option RefFormulation
  | .relationalDatabase => some .sql2008Query
  | .csv | .tsv => some .csv
  | .xml => some (.xpath [])
  | .json | .jsonl => some .jsonPath
  | .other => none

/-- §3.1 "The reference formulation MUST be specified in the case that the data source is a
    relational database, CSV, TSV, XML, or JSON data sources." (Contradicts the defaults above;
    Observation 13.) -/
def refFormulationMust (k : SourceKind) (ls : LogicalSource) : Bool :=
  match k with
  | .relationalDatabase | .csv | .tsv | .xml | .json => ls.referenceFormulation.isSome
  | _ => true

/-- The reference formulation in force: the declared one, else the default for the kind (Core §5
    "If no rml:referenceFormulation is provided, it MUST be inferred as defined for the specific
    type of Iterable"). -/
def effectiveRefFormulation (k : SourceKind) (ls : LogicalSource) : Option RefFormulation :=
  ls.referenceFormulation.orElse (fun _ => defaultRefFormulation k)

/-- §3.1 default iterators: "In the case of CSV or TSV data sources, the value of rml:iterator is
    considered a "row" and must not be specified"; for relational databases "SQL table names ...
    can be converted to a SQL query using the following SQL query template: SELECT * FROM {table}". -/
inductive Iteration where
  | row
  | expression (e : String)
  | sqlQuery (q : String)
  | unspecified
  deriving DecidableEq, Repr

def sqlTableQuery (table : String) : String := "SELECT * FROM " ++ table

def effectiveIteration (k : SourceKind) (ls : LogicalSource) : Iteration :=
  match k, effectiveRefFormulation k ls, ls.iterator with
  | .csv, _, _ | .tsv, _, _ => .row
  | _, some .sql2008Table, some t => .sqlQuery (sqlTableQuery t)
  | _, some .sql2008Query, some q => .sqlQuery q
  | _, _, some e => .expression e
  | _, _, none => .unspecified

/-- §3.1 "The Logical Source definition requires only the source (rml:source) to be specified, all
    other properties are optional. If a property is specified, it MUST only occur once."
    Checked on the mapping graph: the logical source properties that occur more than once. -/
def lsRepeatedProps (g : Graph) (n : Term) : List String :=
  ["source", "referenceFormulation", "iterator"].filter (fun p => (objs g n (rml p)).length > 1)

/-- §3.1 / Core §5: exactly one `rml:source`. -/
def lsHasOneSource (g : Graph) (n : Term) : Bool := (objs g n (rml "source")).length = 1

/-! ## §3.2 Source defaults -/

/-- §3.2 "Defaults to rml:UTF-8 if not specified". -/
def Source.effectiveEncoding (s : Source) : Encoding := s.encoding.getD .utf8
/-- §3.2 "Defaults to no compression." -/
def Source.effectiveCompression (s : Source) : Compression := s.compression.getD .none

/-- §3.2 Source: "zero or one rml:encoding", "zero or one rml:compression" (graph check). -/
def sourceRepeatedProps (g : Graph) (n : Term) : List String :=
  ["encoding", "compression"].filter (fun p => (objs g n (rml p)).length > 1)

/-! ## §3.3 Relative paths -/

/-- §3.3 "If rml:root is not specified, it defaults to rml:CurrentWorkingDirectory." -/
def effectiveRoot (r : Option Root) : Root := r.getD .currentWorkingDirectory

def stripDotSlash : List Char → List Char
  | '.' :: '/' :: r => r
  | r => r

/-- §3.3 the absolute path of an `rml:FilePath` given the processor's current working directory
    and the mapping directory ("relative to the current working directory", "relative to the
    location of the RML mapping", "a string describing an absolute path against which relative
    paths are resolved").  Paths are joined with one `/`; a leading `./` is dropped (path
    resolution itself is not specified; modelling choice). -/
def absolutePath (cwd mappingDir : String) : Access → Option String
  | .filePath r p =>
    let root := match effectiveRoot r with
      | .currentWorkingDirectory => cwd
      | .mappingDirectory => mappingDir
      | .absolute a => a
    if strStartsWith p "/" then some p
    else some ((if strEndsWith root "/" then root else root ++ "/") ++ String.ofList (stripDotSlash p.toList))
  | .other .. => none

/-! ## §4 Logical targets -/

def formats (l : String) : String := "http://www.w3.org/ns/formats/" ++ l

/-- §4.2 "By default, the serialization format is N-Quads". -/
def LogicalTarget.effectiveSerialization (lt : LogicalTarget) : String :=
  lt.serialization.getD (formats "N-Quads")
/-- §4.2.2 "If not specified, defaults to rml:Write." -/
def Target.effectiveMode (t : Target) : Mode := t.mode.getD .write
/-- §4.2 "By default, no compression is applied." / "By default, UTF-8 is used." -/
def Target.effectiveCompression (t : Target) : Compression := t.compression.getD .none
def Target.effectiveEncoding (t : Target) : Encoding := t.encoding.getD .utf8

/-- §4.2.2 which modes are useful for targets ("Not useful for targets" for rml:Read). -/
def Mode.writes : Mode → Bool
  | .read => false
  | _ => true

/-- §4.2.2 modes that keep existing data ("Existing file is kept"). -/
def Mode.truncates : Mode → Bool
  | .write | .writeRead => true
  | _ => false

/-- §7.4 "the Target's serialization format must support named graphs such as N-Quads, JSON-LD or
    TriG" (W3C formats namespace). -/
def supportsNamedGraphs (fmt : String) : Bool :=
  [formats "N-Quads", formats "JSON-LD", formats "TriG"].contains fmt

/-- §7.4 "When a Target contains a serialization format which does not support named graphs and a
    Graph Map is used, the mapping is considered invalid."  Read here as: a graph map's logical
    target must use a serialization that supports named graphs (Observation 15). -/
def graphTargetErrors (M : Mapping) : List String :=
  let gms : List TermMap := (M.triplesMaps.map fun t =>
    t.subjectMap.graphMaps ++ (t.predicateObjectMaps.map (·.graphMaps)).flatten).flatten
  (gms.map fun gm => gm.targets.filterMap fun n =>
    match M.logicalTargets.find? (·.1 = n) with
    | some (_, lt) =>
      if supportsNamedGraphs lt.effectiveSerialization then none
      else some ("IO §7.4 graph map exported to " ++ n ++ " without named-graph serialization")
    | none => none).flatten

end Owl2Verify.SemWeb.Full.Rml

/-! ## Examples -/

namespace Owl2Verify.SemWeb.Full.Rml.IoExamples

open Owl2Verify.SemWeb.Full.Rml Owl2Verify.SemWeb.Full.Rml.Toy

def foaf (l : String) : String := "http://xmlns.com/foaf/0.1/" ++ l

/-- §3.1 defaults and the SQL table template. -/
theorem io_defaults :
    defaultRefFormulation .tsv = some .csv ∧ defaultRefFormulation .jsonl = some .jsonPath ∧
    effectiveIteration .csv (csvSource "data.csv") = .row ∧
    effectiveIteration .relationalDatabase
      { source := { access := .other "d2rq:Database" [] }, referenceFormulation := some .sql2008Table,
        iterator := some "student" } = .sqlQuery "SELECT * FROM student" ∧
    refFormulationMust .json { source := { access := .filePath none "x.json" } } = false := by
  decide

/-- §3.2 example "#JSON": gzip, UTF-16, the empty string as NULL "besides default null
    character"; §3.2 default encoding and compression. -/
theorem source_defaults :
    let s : Source := { access := .filePath none "/path/to/data.json.gz", nulls := [""],
                        compression := some .gzip, encoding := some .utf16 }
    s.effectiveEncoding = .utf16 ∧ s.effectiveCompression = .gzip ∧
    ({ access := .filePath none "x" } : Source).effectiveEncoding = .utf8 ∧
    ({ access := .filePath none "x" } : Source).effectiveCompression = .none ∧
    isNullVal jvModel [""] (.str "") = true ∧ isNullVal jvModel [""] .null = true ∧
    isNullVal jvModel [] (.str "") = false := by
  decide

/-- §3.2 "For a relational database, rml:null "foo" results into the following values considered as
    NULL: {NULL, "foo"}". -/
theorem null_foo :
    isNullVal jvModel ["foo"] .null = true ∧ isNullVal jvModel ["foo"] (.str "foo") = true ∧
    isNullVal jvModel ["foo"] (.str "bar") = false := by
  decide

/-- §3.3 relative paths: "/root/file.xml" for root "/root" and path "file.xml"; the default root
    is the current working directory. -/
theorem relative_paths :
    absolutePath "/cwd" "/maps" (.filePath (some (.absolute "/root")) "file.xml") = some "/root/file.xml" ∧
    absolutePath "/cwd" "/maps" (.filePath (some .mappingDirectory) "./file.json") = some "/maps/file.json" ∧
    absolutePath "/cwd" "/maps" (.filePath none "./file.csv") = some "/cwd/file.csv" := by
  decide

/-- §4.2 target defaults: N-Quads, rml:Write, no compression, UTF-8. -/
theorem target_defaults :
    let lt : LogicalTarget := { target := { access := .filePath none "/data/dump.nq" } }
    lt.effectiveSerialization = formats "N-Quads" ∧ lt.target.effectiveMode = .write ∧
    lt.target.effectiveCompression = .none ∧ lt.target.effectiveEncoding = .utf8 := by
  decide

/-! ### §5–§6 example: the Leverage CSV file -/

def leverage : List It :=
  [ [("id", [.str "0"]), ("name", [.str "Nathan Ford"]), ("nickname", [.str "Mastermind"])],
    [("id", [.str "1"]), ("name", [.str "Sophie Devereaux"]), ("nickname", [.str "Grifter"])],
    [("id", [.str "2"]), ("name", [.str "Eliot Spender"]), ("nickname", [.str "Hitter"])],
    [("id", [.str "3"]), ("name", [.str "Parker"]), ("nickname", [.str "Thief"])],
    [("id", [.str "4"]), ("name", [.str "Alec Hardison"]), ("nickname", [.str "Hacker"])] ]

def leverageLS : LogicalSource :=
  { source := { access := .filePath (some .currentWorkingDirectory) "./Leverage.csv" } }

def envLev : Env It JV := mkEnv [("./Leverage.csv", leverage)]

/-- §6 example mapping: the subject map exports to `<#TargetDump1>`, the `foaf:name` predicate
    map to `<#TargetDump2>`. -/
def levTM : TriplesMap :=
  { name := "TriplesMap", logicalSource := some leverageLS
    subjectMap := { tm := (TermMap.tpl "http://example.com/{id}").withTargets ["TargetDump1"],
                    classes := [foaf "Person"] }
    predicateObjectMaps :=
      [ { predicateMaps := [(TermMap.constIRI (foaf "name")).withTargets ["TargetDump2"]],
          objectMaps := [.term (.ref "name")] },
        { predicateMaps := [.constIRI (foaf "nickname")], objectMaps := [.term (.ref "nickname")] } ] }

def levMapping : Mapping :=
  { triplesMaps := [levTM]
    logicalTargets :=
      [ ("TargetDump1", { target := { access := .filePath none "/data/dump1.nt" },
                          serialization := some (formats "N-Triples") }),
        ("TargetDump2", { target := { access := .filePath none "/data/dump2.ttl.zip", compression := some .zip },
                          serialization := some (formats "Turtle") }) ] }

/-- §6: every triple has the subject, so all 15 go to TargetDump1 and none to the default target;
    the five `foaf:name` triples also go to TargetDump2.  The printed output lists the subjects as
    `<http://example.org/0>`, ... although the template is `http://example.com/{id}`
    (Observation 16); the routing is what is checked. -/
theorem io_section6 :
    (exportedTo envLev levMapping {} (some "TargetDump1")).length = 15 ∧
    (exportedTo envLev levMapping {} (some "TargetDump2")).map (·.1) =
      [ T (I "http://example.com/0") (I (foaf "name")) (S "Nathan Ford"),
        T (I "http://example.com/1") (I (foaf "name")) (S "Sophie Devereaux"),
        T (I "http://example.com/2") (I (foaf "name")) (S "Eliot Spender"),
        T (I "http://example.com/3") (I (foaf "name")) (S "Parker"),
        T (I "http://example.com/4") (I (foaf "name")) (S "Alec Hardison") ] ∧
    exportedTo envLev levMapping {} none = [] := by
  decide +kernel

/-! ### §7 single targets (Friends JSON) -/

def friends : List It :=
  [ [("id", [.num 0]), ("$.name", [.str "Monica Geller"]), ("$.age", [.num 33])],
    [("id", [.num 1]), ("$.name", [.str "Rachel Green"]), ("$.age", [.num 34])],
    [("id", [.num 2]), ("$.name", [.str "Joey Tribbiani"]), ("$.age", [.num 35])],
    [("id", [.num 3]), ("$.name", [.str "Chandler Bing"]), ("$.age", [.num 36])],
    [("id", [.num 4]), ("$.name", [.str "Ross Geller"]), ("$.age", [.num 37])] ]

def envFriends : Env It JV := mkEnv [("Friends.json", friends)]

def friendsTM (sm pName pAge oName oAge : TermMap) (gms : List TermMap := []) : TriplesMap :=
  { name := "TriplesMap", logicalSource := some { source := { access := .filePath none "Friends.json" },
                                                  referenceFormulation := some .jsonPath, iterator := some "$.[*]" }
    subjectMap := { tm := sm, graphMaps := gms }
    predicateObjectMaps :=
      [ { predicateMaps := [pName], objectMaps := [.term oName] },
        { predicateMaps := [pAge], objectMaps := [.term oAge] } ] }

def tgt (n fmt : String) : String × LogicalTarget :=
  (n, { target := { access := .filePath none n }, serialization := some (formats fmt) })

def subjOf (n : Nat) : Term := I ("http://example.org/" ++ toString n)

def nameTriples : List Triple :=
  [ T (subjOf 0) (I (foaf "name")) (S "Monica Geller"), T (subjOf 1) (I (foaf "name")) (S "Rachel Green"),
    T (subjOf 2) (I (foaf "name")) (S "Joey Tribbiani"), T (subjOf 3) (I (foaf "name")) (S "Chandler Bing"),
    T (subjOf 4) (I (foaf "name")) (S "Ross Geller") ]

/-- §7.2 Predicate Map: the `foaf:name` triples go to TargetDump1, the `foaf:age` triples to the
    default target of the processor. -/
theorem io_7_2 :
    let m : Mapping :=
      { triplesMaps := [friendsTM (.tpl "http://example.org/{id}")
          ((TermMap.constIRI (foaf "name")).withTargets ["TargetDump1"]) (.constIRI (foaf "age"))
          (.ref "$.name") (.ref "$.age")]
        logicalTargets := [tgt "TargetDump1" "Turtle"] }
    (exportedTo envFriends m {} (some "TargetDump1")).map (·.1) = nameTriples ∧
    ((exportedTo envFriends m {} none).map (·.1.p)) = List.replicate 5 (I (foaf "age")) := by
  decide +kernel

/-- §7.3 Object Map: the triples whose object comes from the `$.name` object map go to
    TargetDump1, the others to the default target. -/
theorem io_7_3 :
    let m : Mapping :=
      { triplesMaps := [friendsTM (.tpl "http://example.org/{id}") (.constIRI (foaf "name"))
          (.constIRI (foaf "age")) ((TermMap.ref "$.name").withTargets ["TargetDump1"]) (.ref "$.age")]
        logicalTargets := [tgt "TargetDump1" "N-Triples"] }
    (exportedTo envFriends m {} (some "TargetDump1")).map (·.1) = nameTriples ∧
    (exportedTo envFriends m {} none).length = 5 := by
  decide +kernel

/-- §7.4 Graph Map: all triples in the named graph `ex:Friends` go to TargetDump1 (N-Quads); a
    Turtle target for a graph map makes the mapping invalid. -/
theorem io_7_4 :
    let gm := (TermMap.constIRI "http://example.org/Friends").withTargets ["TargetDump1"]
    let m : Mapping :=
      { triplesMaps := [friendsTM (.tpl "http://example.org/{id}") (.constIRI (foaf "name"))
          (.constIRI (foaf "age")) (.ref "$.name") (.ref "$.age") [gm]]
        logicalTargets := [tgt "TargetDump1" "N-Quads"] }
    (exportedTo envFriends m {} (some "TargetDump1")).length = 10 ∧
    (exportedTo envFriends m {} (some "TargetDump1")).all (·.2 = I "http://example.org/Friends") = true ∧
    graphTargetErrors m = [] ∧
    graphTargetErrors { m with logicalTargets := [tgt "TargetDump1" "Turtle"] } =
      ["IO §7.4 graph map exported to TargetDump1 without named-graph serialization"] := by
  decide +kernel

/-- §7.5 Language Map: "All triples with a language tag are exported to the specified targets in
    the Language Map". -/
theorem io_7_5 :
    let m : Mapping :=
      { triplesMaps := [friendsTM (.tpl "http://example.org/{id}") (.constIRI (foaf "name"))
          (.constIRI (foaf "age"))
          ((TermMap.ref "$.name").withLanguageMap ((TermMap.const (S "en")).withTargets ["TargetDump1"]))
          (.ref "$.age")]
        logicalTargets := [tgt "TargetDump1" "N-Triples"] }
    (exportedTo envFriends m {} (some "TargetDump1")).map (·.1.o) =
      [Term.langStr "Monica Geller" "en", Term.langStr "Rachel Green" "en", Term.langStr "Joey Tribbiani" "en",
       Term.langStr "Chandler Bing" "en", Term.langStr "Ross Geller" "en"] := by
  decide +kernel

/-- §7.6 Datatype Map: "All triples with a datatype are exported to the specified targets in the
    Datatype Map" (here `xsd:integer` ages). -/
theorem io_7_6 :
    let m : Mapping :=
      { triplesMaps := [friendsTM (.tpl "http://example.org/{id}") (.constIRI (foaf "name"))
          (.constIRI (foaf "age")) (.ref "$.name")
          ((TermMap.ref "$.age").withDatatypeMap ((TermMap.constIRI (xsd "integer")).withTargets ["TargetDump1"]))]
        logicalTargets := [tgt "TargetDump1" "N-Triples"] }
    (exportedTo envFriends m {} (some "TargetDump1")).map (·.1.o) =
      [N "33", N "34", N "35", N "36", N "37"] := by
  decide +kernel

/-- §8 "If multiple Term Maps of an RDF triple refer multiple times to the same Target, the RDF
    triple is written only once" (§8.5: subject map and both nickname maps refer to targets). -/
theorem io_8_written_once :
    let m : Mapping :=
      { triplesMaps := [friendsTM ((TermMap.tpl "http://example.org/{id}").withTargets ["T1"])
          ((TermMap.constIRI (foaf "name")).withTargets ["T2"]) (.constIRI (foaf "age"))
          ((TermMap.ref "$.name").withTargets ["T2"]) (.ref "$.age")]
        logicalTargets := [tgt "T1" "N-Quads", tgt "T2" "N-Quads"] }
    (exportedTo envFriends m {} (some "T2")).map (·.1) = nameTriples ∧
    (exportedTo envFriends m {} (some "T1")).length = 10 := by
  decide +kernel

/-- IO §6: an undeclared logical target makes the mapping invalid (`mappingErrors`). -/
theorem undeclared_target :
    mappingErrors toySyntax { triplesMaps := [friendsTM (.tpl "http://example.org/{id}")
        ((TermMap.constIRI (foaf "name")).withTargets ["Nowhere"]) (.constIRI (foaf "age"))
        (.ref "$.name") (.ref "$.age")] } = ["IO §6 undeclared logical target Nowhere"] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Rml.IoExamples

/-! ## Delegated parts: Turtle, RFC 3986 resolution, effective properties, other source descriptions -/

namespace Owl2Verify.SemWeb.Full.Rml

/-- RML-Core §3.3 "An RML mapping document is any document written in the Turtle [TURTLE] RDF
    syntax that encodes an RML mapping graph."  The Turtle grammar is delegated: `parse` is the
    Turtle parser (an argument); the document encodes the mapping graph `g` when it parses to it. -/
def encodesMappingGraph (parse : String → Option Graph) (doc : String) (g : Graph) : Prop :=
  parse doc = some g

/-- The mapping read from a mapping document, given a Turtle parser. -/
def readMappingDocument (parse : String → Option Graph) (doc : String) : Option Mapping :=
  (parse doc).map (readMapping ·)

/-- RML-Core §4.1.1 note: the RFC 3986 relative resolution algorithm is delegated (`resolve`);
    "Both algorithms are equivalent if all of the following are true" (the four conditions
    `concatEqualsResolution`): a resolution function agrees with concatenation exactly under
    them.  This is the statement of the note about the delegated algorithm. -/
def ResolutionAgreesWithConcat (resolve : String → String → String) : Prop :=
  ∀ b rel, concatEqualsResolution b rel = true → resolve b rel = b ++ rel

/-- RML-IO §3.3 absolute path with the path-resolution algorithm ("a string describing an
    absolute path against which relative paths are resolved, similar to the Base URI in
    RFC3986") as an argument `resolve root path`. -/
def absolutePathWith (resolve : String → String → String) (cwd mappingDir : String) :
    Access → Option String
  | .filePath r p =>
    let root := match effectiveRoot r with
      | .currentWorkingDirectory => cwd
      | .mappingDirectory => mappingDir
      | .absolute a => a
    if strStartsWith p "/" then some p else some (resolve root p)
  | .other .. => none

/-- The joining used by `absolutePath`. -/
def joinPath (root p : String) : String :=
  (if strEndsWith root "/" then root else root ++ "/") ++ String.ofList (stripDotSlash p.toList)

theorem absolutePath_eq_with (cwd md : String) (a : Access) :
    absolutePath cwd md a = absolutePathWith joinPath cwd md a := by
  cases a <;> rfl

/-- RML-Core §9.2 effective equality with the set of effective properties as an argument:
    "An effective property of a mapping component is a property that has an effect on the mapping
    process ... defined by this specification or other specifications that extend this
    specification." -/
def effPropsWith (eff : Term → Bool) (g : Graph) (n : Term) : List Term :=
  nub' (g.filterMap fun t => if t.s = n ∧ eff t.p then some t.p else none)

def effEqWith (eff : Term → Bool) (g : Graph) : Nat → Term → Term → Bool
  | 0, a, b => a == b
  | n + 1, a, b =>
    a == b ||
    (let pa := effPropsWith eff g a
     let pb := effPropsWith eff g b
     !pa.isEmpty &&
     pa.all (fun p => pb.contains p) && pb.all (fun p => pa.contains p) &&
     pa.all fun p =>
       let va := objsT g a p
       let vb := objsT g b p
       va.length == vb.length &&
       va.all (fun x => vb.any (effEqWith eff g n x)) && vb.all (fun y => va.any (effEqWith eff g n · y)))

theorem effEqWith_default (g : Graph) (n : Nat) :
    effEqWith isEffectiveProp g n = effEq g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext a b
    simp only [effEqWith, effEq, effPropsWith, effProps, ih]

/-- RML-IO §3.2 "The properties of a Source take precedence over the properties of other source
    descriptions, for example: rml:encoding takes precedence over csvw:encoding if both are
    specified."  The value of a property given by the RML Source (`rmlValue`) wins over the value
    from the other description (`other`, CSVW, DCAT, ... delegated). -/
def sourcePrecedence {α : Type} (rmlValue other : Option α) : Option α := rmlValue.or other

theorem rml_encoding_over_csvw :
    sourcePrecedence (some Encoding.utf8) (some Encoding.utf16) = some Encoding.utf8 ∧
    sourcePrecedence (none : Option Encoding) (some Encoding.utf16) = some Encoding.utf16 := by
  decide

end Owl2Verify.SemWeb.Full.Rml
