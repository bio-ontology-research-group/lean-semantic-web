/-!
  Owl2Verify.SemWeb.Full.Swrl.Uri
  Complete Lean translation (completion pass), part 0c, of

    "SWRL: A Semantic Web Rule Language Combining OWL and RuleML"
    W3C Member Submission 21 May 2004, https://www.w3.org/submissions/SWRL/

  URI references for Section 8.6 (`swrlb:resolveURI`, from `op:resolve-uri`, and
  `swrlb:anyURI`): the reference resolution algorithm of RFC 3986, Section 5
  (5.2.2 Transform References, 5.2.3 Merge Paths, 5.2.4 Remove Dot Segments,
  5.3 Component Recomposition), transcribed from the text of the RFC, with
  its examples of 5.4.  Core Lean only.
-/

namespace Owl2Verify.SemWeb.Full.Swrl

/-- The five components of a URI reference (RFC 3986, 3 and Appendix B);
  `none` is "undefined" (the separator was absent), distinct from empty. -/
structure UriRef where
  scheme : Option String
  authority : Option String
  path : String
  query : Option String
  fragment : Option String
  deriving Repr

/-- `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )` (RFC 3986, 3.1). -/
def validScheme (l : List Char) : Bool :=
  match l with
  | [] => false
  | c :: r => (c.isAlpha && c.toNat < 128) &&
      r.all (fun x => (x.isAlphanum && x.toNat < 128) || x == '+' || x == '-' || x == '.')

/-- Parsing into components, following the regular expression of Appendix B
  `^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?`; a leading
  `x:` whose `x` is not a valid scheme makes the reference invalid (`none`). -/
def parseUriRef? (s : String) : Option UriRef :=
  let l := s.toList
  let pre := l.takeWhile (fun c => c != ':' && c != '/' && c != '?' && c != '#')
  let ok : Bool := match l.drop pre.length with
    | ':' :: _ => pre.isEmpty || validScheme pre
    | _ => true
  if !ok then none else
  let (scheme, l1) : Option String × List Char :=
    match l.drop pre.length with
    | ':' :: r => if pre.isEmpty then (none, l) else (some (String.ofList pre), r)
    | _ => (none, l)
  let (auth, l2) : Option String × List Char :=
    match l1 with
    | '/' :: '/' :: r =>
      let a := r.takeWhile (fun c => c != '/' && c != '?' && c != '#')
      (some (String.ofList a), r.drop a.length)
    | _ => (none, l1)
  let path := l2.takeWhile (fun c => c != '?' && c != '#')
  let l3 := l2.drop path.length
  let (query, l4) : Option String × List Char :=
    match l3 with
    | '?' :: r =>
      let q := r.takeWhile (fun c => c != '#')
      (some (String.ofList q), r.drop q.length)
    | _ => (none, l3)
  let fragment : Option String := match l4 with | '#' :: r => some (String.ofList r) | _ => none
  some ⟨scheme, auth, String.ofList path, query, fragment⟩

/-- Component recomposition (RFC 3986, 5.3). -/
def UriRef.recompose (u : UriRef) : String :=
  (match u.scheme with | some s => s ++ ":" | none => "") ++
  (match u.authority with | some a => "//" ++ a | none => "") ++
  u.path ++
  (match u.query with | some q => "?" ++ q | none => "") ++
  (match u.fragment with | some f => "#" ++ f | none => "")

/-- Remove the last segment and its preceding "/" (if any) from the output buffer
  (step 2C of 5.2.4). -/
def dropLastSegment (out : List Char) : List Char :=
  ((out.reverse.dropWhile (fun c => c != '/')).drop 1).reverse

/-- `remove_dot_segments` (5.2.4), with the two buffers: steps 2A to 2E in
  order.  Modelling note: the loop has fuel (the input buffer shortens in every
  step, so its length is enough). -/
def removeDotSegmentsAux : Nat → List Char → List Char → List Char
  | 0, _, out => out
  | n + 1, inp, out =>
    match inp with
    | [] => out
    | '.' :: '.' :: '/' :: r => removeDotSegmentsAux n r out
    | '.' :: '/' :: r => removeDotSegmentsAux n r out
    | '/' :: '.' :: '/' :: r => removeDotSegmentsAux n ('/' :: r) out
    | ['/', '.'] => removeDotSegmentsAux n ['/'] out
    | '/' :: '.' :: '.' :: '/' :: r => removeDotSegmentsAux n ('/' :: r) (dropLastSegment out)
    | ['/', '.', '.'] => removeDotSegmentsAux n ['/'] (dropLastSegment out)
    | ['.'] => removeDotSegmentsAux n [] out
    | ['.', '.'] => removeDotSegmentsAux n [] out
    | c :: r =>
      let (seg, rest) : List Char × List Char :=
        if c == '/' then
          let a := r.takeWhile (fun x => x != '/')
          ('/' :: a, r.drop a.length)
        else
          let a := r.takeWhile (fun x => x != '/')
          (c :: a, r.drop a.length)
      removeDotSegmentsAux n rest (out ++ seg)

/-- `remove_dot_segments` (5.2.4). -/
def removeDotSegments (p : String) : String :=
  String.ofList (removeDotSegmentsAux (p.length + 1) p.toList [])

/-- `merge(Base.path, R.path)` (5.2.3). -/
def mergePaths (b : UriRef) (rpath : String) : String :=
  if b.authority.isSome && b.path.isEmpty then "/" ++ rpath
  else
    let bl := b.path.toList
    let keep := (bl.reverse.dropWhile (fun c => c != '/')).reverse
    String.ofList keep ++ rpath

/-- Transform References (5.2.2), the strict variant: the target `T` of the
  reference `R` relative to the base. -/
def transformReference (b r : UriRef) : UriRef :=
  match r.scheme with
  | some _ =>
    ⟨r.scheme, r.authority, removeDotSegments r.path, r.query, r.fragment⟩
  | none =>
    match r.authority with
    | some _ =>
      ⟨b.scheme, r.authority, removeDotSegments r.path, r.query, r.fragment⟩
    | none =>
      if r.path.isEmpty then
        ⟨b.scheme, b.authority, b.path, (match r.query with | some q => some q | none => b.query),
          r.fragment⟩
      else if r.path.toList.head? == some '/' then
        ⟨b.scheme, b.authority, removeDotSegments r.path, r.query, r.fragment⟩
      else
        ⟨b.scheme, b.authority, removeDotSegments (mergePaths b r.path), r.query, r.fragment⟩

/-- `op:resolve-uri($relative, $base)`: the URI reference `relative` resolved
  against the absolute base URI `base` (5.2); `none` if either is not a valid
  reference or the base has no scheme. -/
def resolveUri? (base rel : String) : Option String :=
  match parseUriRef? base, parseUriRef? rel with
  | some b, some r => if b.scheme.isSome then some (transformReference b r).recompose else none
  | _, _ => none

/-- `swrlb:anyURI`: the URI reference with scheme, host, port, path, query and
  fragment (Section 8.6), by component recomposition (RFC 3986, 5.3) with
  authority `host[:port]`.  An empty string stands for an undefined component
  (modelling choice: the built-in has no way to say "undefined"; Observations). -/
def composeUri? (scheme host port path query fragment : String) : Option String :=
  if host.isEmpty && !port.isEmpty then none
  else
    let opt (s : String) : Option String := if s.isEmpty then none else some s
    some (UriRef.recompose ⟨opt scheme,
      (if host.isEmpty then none else some (host ++ (if port.isEmpty then "" else ":" ++ port))),
      path, opt query, opt fragment⟩)

/-! ## Checks: RFC 3986, 5.2.4 and 5.4 -/

/-- The base URI of RFC 3986, 5.4. -/
def rfcBase : String := "http://a/b/c/d;p?q"

/-- 5.4.1 Normal Examples (reference, target). -/
def rfcNormal : List (String × String) :=
  [("g:h", "g:h"), ("g", "http://a/b/c/g"), ("./g", "http://a/b/c/g"),
   ("g/", "http://a/b/c/g/"), ("/g", "http://a/g"), ("//g", "http://g"),
   ("?y", "http://a/b/c/d;p?y"), ("g?y", "http://a/b/c/g?y"),
   ("#s", "http://a/b/c/d;p?q#s"), ("g#s", "http://a/b/c/g#s"),
   ("g?y#s", "http://a/b/c/g?y#s"), (";x", "http://a/b/c/;x"),
   ("g;x", "http://a/b/c/g;x"), ("g;x?y#s", "http://a/b/c/g;x?y#s"),
   ("", "http://a/b/c/d;p?q"), (".", "http://a/b/c/"), ("./", "http://a/b/c/"),
   ("..", "http://a/b/"), ("../", "http://a/b/"), ("../g", "http://a/b/g"),
   ("../..", "http://a/"), ("../../", "http://a/"), ("../../g", "http://a/g")]

/-- 5.4.2 Abnormal Examples (reference, target). -/
def rfcAbnormal : List (String × String) :=
  [("../../../g", "http://a/g"), ("../../../../g", "http://a/g"),
   ("/./g", "http://a/g"), ("/../g", "http://a/g"), ("g.", "http://a/b/c/g."),
   (".g", "http://a/b/c/.g"), ("g..", "http://a/b/c/g.."), ("..g", "http://a/b/c/..g"),
   ("./../g", "http://a/b/g"), ("./g/.", "http://a/b/c/g/"), ("g/./h", "http://a/b/c/g/h"),
   ("g/../h", "http://a/b/c/h"), ("g;x=1/./y", "http://a/b/c/g;x=1/y"),
   ("g;x=1/../y", "http://a/b/c/y"), ("g?y/./x", "http://a/b/c/g?y/./x"),
   ("g?y/../x", "http://a/b/c/g?y/../x"), ("g#s/./x", "http://a/b/c/g#s/./x"),
   ("g#s/../x", "http://a/b/c/g#s/../x")]

/-- RFC 3986, 5.4.1: all normal examples resolve as stated. -/
theorem rfc3986_normal_examples :
    rfcNormal.all (fun (r, t) => resolveUri? rfcBase r == some t) = true := by decide

/-- RFC 3986, 5.4.2: all abnormal examples resolve as stated. -/
theorem rfc3986_abnormal_examples :
    rfcAbnormal.all (fun (r, t) => resolveUri? rfcBase r == some t) = true := by decide

/-- RFC 3986, 5.2.4: the two worked examples of `remove_dot_segments`. -/
example : removeDotSegments "/a/b/c/./../../g" = "/a/g" := by decide
example : removeDotSegments "mid/content=5/../6" = "mid/6" := by decide

/-- 5.3: recomposition keeps "undefined" and "empty" apart. -/
example : (parseUriRef? "http://a/b?#").map UriRef.recompose = some "http://a/b?#" := by decide
example : (parseUriRef? "http://a/b").map UriRef.recompose = some "http://a/b" := by decide
/-- A relative base is not allowed; a bad scheme is not a reference. -/
example : resolveUri? "b/c" "g" = none := by decide
example : (parseUriRef? "1a:b").isNone = true := by decide
/-- `swrlb:anyURI`: scheme, host, port, path, query, fragment. -/
example : composeUri? "http" "example.org" "8080" "/a/b" "q=1" "top"
    = some "http://example.org:8080/a/b?q=1#top" := by decide

end Owl2Verify.SemWeb.Full.Swrl
