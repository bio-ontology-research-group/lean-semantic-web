import Owl2Verify.SemWeb.Full.Csvw.Annotate

/-!
  Owl2Verify.SemWeb.Full.Csvw.Csv2Json

  Generating JSON from Tabular Data on the Web (W3C Recommendation 17 December 2015):
  §4.2.1 minimal mode, §4.2.2 standard mode, §4.3 generating objects, §4.4 generating nested
  objects, §4.5 interpreting datatypes, §5 JSON-LD to JSON.
-/

namespace Owl2Verify.SemWeb.Full.Csvw

/-- §4.5 "Cell values are expressed in the JSON output according to the cell value's
    datatype": boolean ↦ JSON boolean, numeric ↦ JSON number, otherwise string.  The special
    double values INF, -INF and NaN have no JSON number; they are output as strings
    (Observation J2). -/
def atomJson : Atom → Option Json
  | .null => none
  | .val lex dt _ _ =>
    match csv2jsonPrim dt with
    | .boolean => some (.bool (lex = "true" || lex = "1"))
    | .number =>
      match lexDouble (chars lex) with
      | some (.fin d) => some (.num d)
      | _ => some (.str lex)
    | .string => some (.str lex)

/-- §5 JSON-LD to JSON: "Name-value pairs whose value is an object using the [json-ld] keyword
    @value ... are transformed to ... V"; "{ "@id": "V[url]" } are transformed to ... V[url]";
    "URLs which were the value of objects using the [json-ld] keyword @type are compacted".
    The second rule is applied to objects whose only member is `@id`: the evident reading of
    the rule (Observation J3; the review, NDW-58, confirmed this is a reading, not a defect). -/
def jsonldToJson : Nat → Json → Json
  | 0, v => v
  | f + 1, .arr xs => .arr (xs.map (jsonldToJson f))
  | f + 1, j@(.obj kvs) =>
    match j.get? "@value" with
    | some v => v
    | none =>
      match kvs with
      | [("@id", .str u)] => .str u
      | _ => .obj (kvs.map fun (k, v) =>
          if k = "@type" then (k, match v with
            | .str s => .str (compactUrl s)
            | .arr ts => .arr (ts.map fun t => match t with | .str s => .str (compactUrl s) | x => x)
            | x => x)
          else (k, jsonldToJson f v))
  | _ + 1, v => v

def annotationsJson (notes : List Json) (others : List (String × Json)) : List (String × Json) :=
  (if notes.isEmpty then [] else [("notes", jsonldToJson mdFuel (.arr notes))]) ++
  others.map fun (k, v) => (k, jsonldToJson mdFuel v)

/-- §4.3 step 2.4: "If name N occurs more than once within object S[i], the name-value pairs
    ... MUST be compacted to form a single name-value pair with name N and whose value is an
    array containing all values ... (i.e. arrays of values are flattened)."  The merged pair
    takes the position of the first occurrence. -/
def mergeNames (kvs : List (String × Json)) : List (String × Json) :=
  let names := dedupS (kvs.map Prod.fst)
  names.map fun n =>
    let vs := (kvs.filter (·.1 = n)).map Prod.snd
    match vs with
    | [v] => (n, v)
    | _ => (n, .arr (vs.flatMap fun v => match v with | .arr xs => xs | x => [x]))

/-- A generated object with the cells that refer to it (needed by §4.4). -/
structure SubjObj where
  id : Option String
  members : List (String × Json)
  /-- (name, value URL) of the cells with a value URL, in column order. -/
  links : List (String × String)

/-- §4.3 Generating Objects, for one row. -/
def generateObjects (t : Table) (r : Row) : List SubjObj :=
  let visible := r.cells.filter fun c => match t.column? c.column with
    | some col => !col.suppressOutput | none => false
  -- step 1: the unique subjects, in order of first occurrence (none = default subject)
  let subjects := visible.foldl (fun (acc : List (Option String)) c =>
    if acc.contains c.aboutUrl then acc else acc ++ [c.aboutUrl]) []
  -- step 2: subjects with at least one cell with a non-null value or value URL
  let hasContent (c : Cell) : Bool := c.valueUrl.isSome || !c.value.isNull
  (subjects.filter fun s => visible.any fun c => c.aboutUrl = s && hasContent c).map fun s =>
    let cells := visible.filter (·.aboutUrl = s)
    let pairs := cells.filterMap fun c =>
      let col := (t.column? c.column).getD default
      -- step 2.3.1 the name
      let N := match c.propertyUrl with
        | some u => compactUrl u
        | none => P_decode (col.name.getD "")
      match c.valueUrl with
      -- step 2.3.2
      | some v => some (N, Json.str (if N = "@type" then compactUrl v else v))
      | none =>
        match c.value with
        -- step 2.3.3
        | .list as => if as.isEmpty then none else some (N, Json.arr (as.filterMap atomJson))
        -- step 2.3.4
        | .one a => (atomJson a).map (N, ·)
    let links := cells.filterMap fun c => c.valueUrl.map fun v =>
      let col := (t.column? c.column).getD default
      (match c.propertyUrl with | some u => compactUrl u | none => P_decode (col.name.getD ""), v)
    { id := s, members := (match s with | some i => [("@id", Json.str i)] | none => []) ++ mergeNames pairs,
      links := links }
where
  /-- "the URI decoded value of the name annotation" (ASCII percent-decoding, as the sample
      `Params.percentDecode`). -/
  P_decode (s : String) : String := String.ofList (pctDecodeL (chars s))

/-! ## §4.4 Generating nested objects -/

/-- A forest over object indices: each vertex is an object index with its children. -/
inductive Tree where
  | node (i : Nat) (children : List Tree)

def Tree.root : Tree → Nat
  | .node i _ => i

mutual
def Tree.contains : Tree → Nat → Bool
  | .node i cs, j => i = j || Tree.containsL cs j
def Tree.containsL : List Tree → Nat → Bool
  | [], _ => false
  | t :: ts, j => t.contains j || Tree.containsL ts j
end

mutual
/-- Add `child` as a child of vertex `n` wherever `n` occurs. -/
def Tree.addChild : Tree → Nat → Tree → Tree
  | .node i cs, n, c => if i = n then .node i (cs ++ [c]) else .node i (Tree.addChildL cs n c)
def Tree.addChildL : List Tree → Nat → Tree → List Tree
  | [], _, _ => []
  | t :: ts, n, c => t.addChild n c :: Tree.addChildL ts n c
end

/-- The nesting algorithm, steps 1-3: the forest, as a list of trees over indices
    `0..n-1`. -/
def nestForest (objs : List SubjObj) : List Tree :=
  -- step 1: value URLs occurring only once among the cells of the row
  let allV := objs.flatMap (fun o => o.links.map Prod.snd)
  let urlList := allV.filter fun v => (allV.filter (· = v)).length = 1
  let idx := (List.range objs.length).zip objs
  idx.foldl (fun (F : List Tree) (i, o) =>
    -- step 3.2: a vertex for S[i]
    let F := if Tree.containsL F i then F else F ++ [.node i []]
    -- step 3.3
    o.links.foldl (fun (F : List Tree) (_, v) =>
      if !urlList.contains v then F else
      match idx.find? (fun (j, o') => j ≠ i && o'.id = some v) with
      | none => F
      | some (j, _) =>
        let rootOfI := (F.find? (·.contains i)).map Tree.root
        -- 3.3.1.1: the root of the tree containing N represents S[j]
        if rootOfI = some j then F
        -- 3.3.1.2: a root vertex M representing S[j]
        else match F.find? (·.root = j) with
          | some m => Tree.addChildL (F.filter (·.root ≠ j)) i m
          -- 3.3.1.3: a new vertex
          | none => Tree.addChildL F i (.node j [])) F) []

/-- Step 4: "the name-value pair in object S[j] associated with the edge ... MUST be modified
    such that the (literal) value, V[url], from that name-value pair is replaced by object
    S[i]". -/
def renderTree (objs : List SubjObj) : Nat → Tree → Json
  | 0, _ => .null
  | f + 1, .node i cs =>
    let o := objs.getD i { id := none, members := [], links := [] }
    let kids := cs.map fun c => (c.root, renderTree objs f c)
    let idOf (k : Nat) : Option String := (objs.getD k { id := none, members := [], links := [] }).id
    let replace (v : Json) : Json := match v with
      | .str s => match kids.find? (fun (k, _) => idOf k = some s) with
        | some (_, x) => x
        | none => v
      | .arr xs => .arr (xs.map fun x => match x with
        | .str s => match kids.find? (fun (k, _) => idOf k = some s) with
          | some (_, y) => y
          | none => x
        | _ => x)
      | _ => v
    .obj (o.members.map fun (k, v) => if k = "@id" then (k, v) else (k, replace v))

/-- §4.4 step 5: the root objects. -/
def nestedObjects (objs : List SubjObj) : List Json :=
  (nestForest objs).map (renderTree objs (objs.length + 1))

/-! ## §4.2 The two modes -/

def rowObjects (t : Table) (r : Row) : List Json := nestedObjects (generateObjects t r)

/-- §4.2.1 Minimal mode. -/
def csv2jsonMinimal (g : TableGroup) : Json :=
  .arr ((g.tables.filter (!·.suppressOutput)).flatMap fun t => t.rows.flatMap (rowObjects t))

/-- §4.2.2 Standard mode. -/
def csv2jsonStandard (g : TableGroup) : Json :=
  .obj ((match g.id with | some i => [("@id", Json.str i)] | none => []) ++
    annotationsJson g.notes g.others ++
    [("tables", .arr ((g.tables.filter (!·.suppressOutput)).map fun t =>
      .obj ((match t.id with | some i => [("@id", Json.str i)] | none => []) ++
        [("url", Json.str (t.url.getD ""))] ++
        annotationsJson t.notes t.others ++
        [("row", .arr (t.rows.map fun r =>
          .obj ([("rownum", Json.int r.number)] ++
            (match r.sourceNumber with
             | some k => [("url", Json.str (stripFragment (t.url.getD "") ++ "#row=" ++ natToStr k))]
             | none => []) ++
            (match r.titles with
             | [] => []
             | [(v, _)] => [("titles", Json.str v)]
             | ts => [("titles", Json.arr (ts.map (Json.str ·.1)))]) ++
            annotationsJson [] r.others ++
            [("describes", .arr (rowObjects t r))])))])))])

end Owl2Verify.SemWeb.Full.Csvw
