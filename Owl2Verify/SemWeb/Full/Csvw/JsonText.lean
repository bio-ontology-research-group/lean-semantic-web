import Owl2Verify.SemWeb.Full.Csvw.Datatypes

/-!
  Owl2Verify.SemWeb.Full.Csvw.JsonText

  A small JSON (RFC 7159) text parser, used so that metadata documents and expected JSON
  outputs of the examples can be transcribed verbatim.  Not part of the CSVW specifications
  (they take JSON parsing for granted).  Simplifications: `\uXXXX` escapes are decoded one
  code unit at a time (surrogate pairs are not combined); numbers are read with the XSD
  double lexical rules (`lexDouble`), which accept a superset of JSON numbers.
-/

namespace Owl2Verify.SemWeb.Full.Csvw

def skipWsJ : List Char → List Char
  | c :: r => if c = ' ' || c = '\n' || c = '\r' || c = '\t' then skipWsJ r else c :: r
  | [] => []

def hex4 (a b c d : Char) : Option Nat :=
  match hexVal a, hexVal b, hexVal c, hexVal d with
  | some w, some x, some y, some z => some (((w * 16 + x) * 16 + y) * 16 + z)
  | _, _, _, _ => none

/-- A JSON string body after the opening quote; reversed accumulator. -/
def pStr : List Char → List Char → Option (String × List Char)
  | [], _ => none
  | '"' :: r, acc => some (String.ofList acc.reverse, r)
  | '\\' :: e :: r, acc =>
    match e with
    | '"' => pStr r ('"' :: acc) | '\\' => pStr r ('\\' :: acc) | '/' => pStr r ('/' :: acc)
    | 'b' => pStr r ('\x08' :: acc) | 'f' => pStr r ('\x0c' :: acc)
    | 'n' => pStr r ('\n' :: acc) | 'r' => pStr r ('\r' :: acc) | 't' => pStr r ('\t' :: acc)
    | 'u' => match r with
      | a :: b :: c :: d :: r' => (hex4 a b c d).bind fun n => pStr r' (Char.ofNat n :: acc)
      | _ => none
    | _ => none
  | c :: r, acc => pStr r (c :: acc)

def isNumChar (c : Char) : Bool := isDigit c || c = '-' || c = '+' || c = '.' || c = 'e' || c = 'E'

def spanNum : List Char → List Char × List Char
  | c :: r => if isNumChar c then let (a, b) := spanNum r; (c :: a, b) else ([], c :: r)
  | [] => ([], [])

mutual
def pVal : Nat → List Char → Option (Json × List Char)
  | 0, _ => none
  | f + 1, l =>
    match skipWsJ l with
    | '{' :: r => pObj f (skipWsJ r) []
    | '[' :: r => pArr f (skipWsJ r) []
    | '"' :: r => (pStr r []).map fun (s, r') => (.str s, r')
    | 't' :: 'r' :: 'u' :: 'e' :: r => some (.bool true, r)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some (.bool false, r)
    | 'n' :: 'u' :: 'l' :: 'l' :: r => some (.null, r)
    | r =>
      let (n, r') := spanNum r
      match lexDouble n with
      | some (.fin d) => if n.isEmpty then none else some (.num d, r')
      | _ => none
def pArr : Nat → List Char → List Json → Option (Json × List Char)
  | 0, _, _ => none
  | _ + 1, ']' :: r, acc => some (.arr acc.reverse, r)
  | f + 1, l, acc =>
    match pVal f l with
    | none => none
    | some (v, r) =>
      match skipWsJ r with
      | ',' :: r' =>
        -- RFC 8259 §5: a value must follow the comma (no trailing comma)
        match skipWsJ r' with
        | ']' :: _ => none
        | r4 => pArr f r4 (v :: acc)
      | ']' :: r' => some (.arr (v :: acc).reverse, r')
      | _ => none
def pObj : Nat → List Char → List (String × Json) → Option (Json × List Char)
  | 0, _, _ => none
  | _ + 1, '}' :: r, acc => some (.obj acc.reverse, r)
  | f + 1, '"' :: l, acc =>
    match pStr l [] with
    | none => none
    | some (k, r) =>
      match skipWsJ r with
      | ':' :: r' =>
        match pVal f r' with
        | none => none
        | some (v, r'') =>
          match skipWsJ r'' with
          | ',' :: r3 =>
            -- RFC 8259 §4: a member must follow the comma (no trailing comma)
            match skipWsJ r3 with
            | '}' :: _ => none
            | r4 => pObj f r4 ((k, v) :: acc)
          | '}' :: r3 => some (.obj ((k, v) :: acc).reverse, r3)
          | _ => none
      | _ => none
  | _ + 1, _, _ => none
end

/-- Parse a complete JSON text (`.null` on a syntax error).  Completion pass (December 2026):
    trailing commas in objects and arrays are now rejected (RFC 8259 §4, §5); the first pass
    accepted them. -/
def parseJson (s : String) : Json :=
  let l := chars s
  match pVal (2 * l.length + 2) l with
  | some (j, r) => if skipWsJ r = [] then j else .null
  | none => .null

/-- JSON equality with object members compared as sets (member order is insignificant). -/
def jsonEquiv : Nat → Json → Json → Bool
  | 0, _, _ => false
  | f + 1, .arr xs, .arr ys => xs.length = ys.length && (xs.zip ys).all fun (x, y) => jsonEquiv f x y
  | f + 1, .obj xs, .obj ys =>
    xs.length = ys.length &&
    xs.all fun (k, v) => match ys.find? (·.1 = k) with
      | some (_, w) => jsonEquiv f v w
      | none => false
  | _ + 1, .num a, .num b => a.cmp b = .eq
  | _ + 1, a, b => a == b

example : parseJson "{\"a\": [1, 2.5, \"x\\n\"], \"b\": null, \"c\": true}" ==
    .obj [("a", .arr [Json.int 1, .num ⟨25, -1⟩, .str "x\n"]), ("b", .null), ("c", .bool true)] := by
  decide +kernel

/-- RFC 8259: trailing commas are not JSON. -/
example : (parseJson "{\"a\": 1,}" == .null) = true ∧ (parseJson "[1,]" == .null) = true ∧
    (parseJson "[1, 2]" == .arr [Json.int 1, Json.int 2]) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Csvw
