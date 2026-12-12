import Owl2Verify.SemWeb.Full.IriLang.Uri

/-!
  Owl2Verify.SemWeb.Full.IriLang.Resolve

  RFC 3986 section 5 (Reference Resolution) and section 4.4 (same-document reference):

  * §5.1 establishing a base URI (the four layers of precedence, the requirement to make a base
    obtained from a reference absolute and strip its fragment);
  * §5.2.2 the transform-references pseudocode, with the `strict` flag;
  * §5.2.3 merge, §5.2.4 remove_dot_segments (the two-buffer method, step by step, with a
    trace that reproduces both tables of §5.2.4);
  * §5.4 every normal and abnormal example as a check (42 cases, the "http:g" case for both a
    strict and a non-strict parser), plus the check that every target is a URI.
-/

namespace Owl2Verify.SemWeb.Full.IriLang

/-! ## §5.2.4 remove_dot_segments -/

/-- The rule of §5.2.4 step 2 that applied. -/
inductive DotRule | A | B | C | D | E
deriving DecidableEq, Repr

/-- §5.2.4 2C: "remove the last segment and its preceding "/" (if any) from the output
buffer". -/
def removeLastSegment (out : Str) : Str :=
  let rev := out.reverse
  let rest := rev.dropWhile (· != '/')
  (rest.drop 1).reverse

/-- §5.2.4 2E: "the first path segment in the input buffer ..., including the initial "/"
character (if any) and any subsequent characters up to, but not including, the next "/"
character or the end of the input buffer". -/
def firstSeg (inp : Str) : Str :=
  match inp with
  | '/' :: r => '/' :: r.takeWhile (· != '/')
  | _ => inp.takeWhile (· != '/')

theorem firstSeg_pos (inp : Str) (h : inp ≠ []) : 0 < (firstSeg inp).length := by
  match inp, h with
  | c :: r, _ =>
    by_cases hc : c = '/'
    · subst hc; simp [firstSeg]
    · have : firstSeg (c :: r) = (c :: r).takeWhile (· != '/') := by
        unfold firstSeg; split <;> simp_all
      have hc' : (c != '/') = true := by simp [hc]
      rw [this]; simp [List.takeWhile, hc']

/-- One iteration of the loop of §5.2.4 step 2 on (input buffer, output buffer), for a
non-empty input buffer.  "/." and "/.." count as prefixes only when "." or ".." is a complete
path segment, i.e. when followed by "/" (covered by "/./", "/../") or by the end of the
buffer. -/
def dotStep (inp out : Str) : DotRule × Str × Str :=
  -- A. "If the input buffer begins with a prefix of "../" or "./", then remove that prefix"
  if startsWith inp (S "../") then (.A, inp.drop 3, out)
  else if startsWith inp (S "./") then (.A, inp.drop 2, out)
  -- B. "if the input buffer begins with a prefix of "/./" or "/.", where "." is a complete
  -- path segment, then replace that prefix with "/" in the input buffer"
  else if startsWith inp (S "/./") then (.B, '/' :: inp.drop 3, out)
  else if inp == S "/." then (.B, S "/", out)
  -- C. "/../" or "/..": replace with "/" and remove the last output segment
  else if startsWith inp (S "/../") then (.C, '/' :: inp.drop 4, removeLastSegment out)
  else if inp == S "/.." then (.C, S "/", removeLastSegment out)
  -- D. "if the input buffer consists only of "." or "..", then remove that"
  else if inp == S "." || inp == S ".." then (.D, [], out)
  -- E. "move the first path segment in the input buffer to the end of the output buffer,
  -- including the initial "/" character (if any) and any subsequent characters up to, but
  -- not including, the next "/" character or the end of the input buffer"
  else
    let seg := firstSeg inp
    (.E, inp.drop seg.length, out ++ seg)

/-- The loop of §5.2.4 step 2, recording (rule, output buffer, input buffer) after each
iteration.  `fuel` bounds the iterations; `rdsTrace` supplies `length + 1`, which suffices
(`dotStep_decreases`). -/
def dotLoop : Nat → Str → Str → List (DotRule × Str × Str)
  | 0, _, _ => []
  | fuel + 1, inp, out =>
    if inp.isEmpty then []
    else
      let (r, inp', out') := dotStep inp out
      (r, out', inp') :: dotLoop fuel inp' out'

/-- The final output buffer of the loop. -/
def dotRun : Nat → Str → Str → Str
  | 0, _, out => out
  | fuel + 1, inp, out =>
    if inp.isEmpty then out
    else
      let (_, inp', out') := dotStep inp out
      dotRun fuel inp' out'

/-- §5.2.4: "1. The input buffer is initialized with the now-appended path components and the
output buffer is initialized to the empty string ... 3. Finally, the output buffer is returned
as the result of remove_dot_segments." -/
def removeDotSegments (p : Str) : Str := dotRun (p.length + 1) p []

/-- The trace of states shown in the tables of §5.2.4. -/
def rdsTrace (p : Str) : List (DotRule × Str × Str) := dotLoop (p.length + 1) p []

/-- Every iteration of §5.2.4 step 2 shortens the input buffer, so the loop ends within
`length + 1` iterations. -/
theorem dotStep_decreases (inp out : Str) (h : inp ≠ []) :
    (dotStep inp out).2.1.length < inp.length := by
  have hpos : 0 < inp.length := by cases inp <;> simp_all
  have hseg := firstSeg_pos inp h
  unfold dotStep
  simp only [startsWith, S] at *
  split
  · rename_i h1; simp at h1; have := h1.2; simp; omega
  split
  · rename_i h1; simp at h1; have := h1.2; simp; omega
  split
  · rename_i h1; simp at h1; have := h1.2; simp; omega
  split
  · rename_i h1; simp at h1; subst h1; simp
  split
  · rename_i h1; simp at h1; have := h1.2; simp; omega
  split
  · rename_i h1; simp at h1; subst h1; simp
  split
  · simp; omega
  · simp only [List.length_drop]; omega

/-- §5.2.4, first table: the trace for "/a/b/c/./../../g". -/
theorem rds_table_1 :
    rdsTrace (S "/a/b/c/./../../g") =
      [(.E, S "/a", S "/b/c/./../../g"), (.E, S "/a/b", S "/c/./../../g"),
       (.E, S "/a/b/c", S "/./../../g"), (.B, S "/a/b/c", S "/../../g"),
       (.C, S "/a/b", S "/../g"), (.C, S "/a", S "/g"), (.E, S "/a/g", [])] := by decide +kernel

/-- §5.2.4, second table: the trace for "mid/content=5/../6". -/
theorem rds_table_2 :
    rdsTrace (S "mid/content=5/../6") =
      [(.E, S "mid", S "/content=5/../6"), (.E, S "mid/content=5", S "/../6"),
       (.C, S "mid", S "/6"), (.E, S "mid/6", [])] := by decide +kernel

theorem rds_examples :
    removeDotSegments (S "/a/b/c/./../../g") = S "/a/g" ∧
    removeDotSegments (S "mid/content=5/../6") = S "mid/6" := by decide +kernel

/-! ## §5.2.3 merge -/

/-- §5.2.3 Merge Paths: "If the base URI has a defined authority component and an empty path,
then return a string consisting of "/" concatenated with the reference's path; otherwise,
return a string consisting of the reference's path component appended to all but the last
segment of the base URI's path (i.e., excluding any characters after the right-most "/" in the
base URI path, or excluding the entire base URI path if it does not contain any "/"
characters)."  The base is passed whole (erratum 2933, held: `merge(Base, R)`). -/
def merge (base : URIRef) (rpath : Str) : Str :=
  if base.authority.isSome && base.path.isEmpty then '/' :: rpath
  else ((base.path.reverse.dropWhile (· != '/')).reverse) ++ rpath

/-! ## §5.2.2 Transform References -/

/-- §5.2.2 Transform References, the pseudocode after the strictness test, literally. -/
def transformCore (base R : URIRef) : URIRef :=
  match R.scheme with
  | some sc =>
    { scheme := some sc, authority := R.authority, path := removeDotSegments R.path,
      query := R.query, fragment := R.fragment }
  | none =>
    match R.authority with
    | some au =>
      { scheme := base.scheme, authority := some au, path := removeDotSegments R.path,
        query := R.query, fragment := R.fragment }
    | none =>
      if R.path.isEmpty then
        { scheme := base.scheme, authority := base.authority, path := base.path,
          query := if R.query.isSome then R.query else base.query, fragment := R.fragment }
      else if startsWith R.path (S "/") then
        { scheme := base.scheme, authority := base.authority, path := removeDotSegments R.path,
          query := R.query, fragment := R.fragment }
      else
        { scheme := base.scheme, authority := base.authority,
          path := removeDotSegments (merge base R.path), query := R.query, fragment := R.fragment }

/-- §5.2.2 Transform References.  `strict = false` is the non-strict parser that "may ignore a
scheme in the reference if it is identical to the base URI's scheme" (compared literally, as
the pseudocode `R.scheme == Base.scheme`). -/
def transform (strict : Bool) (base R0 : URIRef) : URIRef :=
  transformCore base (if !strict && R0.scheme == base.scheme then { R0 with scheme := none } else R0)

/-- §5.2 + §5.3: parse the base (§5.2.1) and the reference, transform, recompose. -/
def resolve (strict : Bool) (base ref : Str) : Str :=
  recompose (transform strict (parse base) (parse ref))

/-! ## §5.1 Establishing a base URI -/

/-- §5.1: remove the fragment of a URI ("stripped of any fragment component"). -/
def stripFragment (s : Str) : Str := recompose { parse s with fragment := none }

/-- §5.1: the four layers, innermost first: (5.1.1) base URI embedded in content, (5.1.2) base
URI of the encapsulating entity, (5.1.3) URI used to retrieve the entity, and (5.1.4) the
application-dependent default (a parameter).  "If the base URI is obtained from a URI
reference, then that reference must be converted to absolute form and stripped of any fragment
component prior to its use as a base URI": a reference found at one layer is resolved against
the base established by the outer layers. -/
structure BaseLayers where
  embedded : Option Str
  encapsulating : Option Str
  retrieval : Option Str
  appDefault : Str

/-- Establish the base: the innermost defined layer, made absolute against the outer layers,
fragment removed. -/
def establishBaseList (strict : Bool) : List (Option Str) → Str → Str
  | [], dflt => stripFragment dflt
  | none :: rest, dflt => establishBaseList strict rest dflt
  | some r :: rest, dflt => stripFragment (resolve strict (establishBaseList strict rest dflt) r)

def establishBase (strict : Bool) (L : BaseLayers) : Str :=
  establishBaseList strict [L.embedded, L.encapsulating, L.retrieval] L.appDefault

/-- §5.1: "A base URI must conform to the <absolute-URI> syntax rule". -/
def baseOk (b : Str) : Bool := isAbsoluteURI b

/-! ## §4.4 Same-document reference -/

/-- §4.4: "When a URI reference refers to a URI that is, aside from its fragment component (if
any), identical to the base URI (Section 5.1), that reference is called a "same-document"
reference." -/
def isSameDocument (strict : Bool) (base ref : Str) : Bool :=
  stripFragment (resolve strict base ref) == stripFragment base

/-! ## §5.4 Reference Resolution Examples, base "http://a/b/c/d;p?q" -/

/-- §5.4: "Within a representation with a well defined base URI of http://a/b/c/d;p?q". -/
def base54 : Str := S "http://a/b/c/d;p?q"

/-- §5.4.1 Normal Examples (23 cases), for a strict parser. -/
def normalExamples : List (String × String) :=
  [("g:h", "g:h"), ("g", "http://a/b/c/g"), ("./g", "http://a/b/c/g"),
   ("g/", "http://a/b/c/g/"), ("/g", "http://a/g"), ("//g", "http://g"),
   ("?y", "http://a/b/c/d;p?y"), ("g?y", "http://a/b/c/g?y"), ("#s", "http://a/b/c/d;p?q#s"),
   ("g#s", "http://a/b/c/g#s"), ("g?y#s", "http://a/b/c/g?y#s"), (";x", "http://a/b/c/;x"),
   ("g;x", "http://a/b/c/g;x"), ("g;x?y#s", "http://a/b/c/g;x?y#s"), ("", "http://a/b/c/d;p?q"),
   (".", "http://a/b/c/"), ("./", "http://a/b/c/"), ("..", "http://a/b/"), ("../", "http://a/b/"),
   ("../g", "http://a/b/g"), ("../..", "http://a/"), ("../../", "http://a/"),
   ("../../g", "http://a/g")]

/-- §5.4.2 Abnormal Examples (18 cases besides "http:g"), for a strict parser. -/
def abnormalExamples : List (String × String) :=
  [("../../../g", "http://a/g"), ("../../../../g", "http://a/g"),
   ("/./g", "http://a/g"), ("/../g", "http://a/g"), ("g.", "http://a/b/c/g."),
   (".g", "http://a/b/c/.g"), ("g..", "http://a/b/c/g.."), ("..g", "http://a/b/c/..g"),
   ("./../g", "http://a/b/g"), ("./g/.", "http://a/b/c/g/"), ("g/./h", "http://a/b/c/g/h"),
   ("g/../h", "http://a/b/c/h"), ("g;x=1/./y", "http://a/b/c/g;x=1/y"),
   ("g;x=1/../y", "http://a/b/c/y"),
   ("g?y/./x", "http://a/b/c/g?y/./x"), ("g?y/../x", "http://a/b/c/g?y/../x"),
   ("g#s/./x", "http://a/b/c/g#s/./x"), ("g#s/../x", "http://a/b/c/g#s/../x")]

/-- §5.4.1: all 23 normal examples. -/
theorem normal_examples_5_4_1 :
    normalExamples.all (fun (r, t) => resolve true base54 (S r) == S t) = true := by decide +kernel

/-- §5.4.2: all 18 abnormal examples other than "http:g". -/
theorem abnormal_examples_5_4_2 :
    abnormalExamples.all (fun (r, t) => resolve true base54 (S r) == S t) = true := by decide +kernel

/-- §5.4.2: `"http:g" = "http:g" ; for strict parsers / "http://a/b/c/g" ; for backward
compatibility`. -/
theorem http_g_example :
    resolve true base54 (S "http:g") = S "http:g" ∧
    resolve false base54 (S "http:g") = S "http://a/b/c/g" := by decide +kernel

/-- The non-strict parser gives the same targets on all the other 41 examples. -/
theorem nonstrict_agrees :
    (normalExamples ++ abnormalExamples).all
      (fun (r, t) => resolve false base54 (S r) == S t) = true := by decide +kernel

/-- §5: "the result is a string matching the <URI> syntax rule of Section 3": every target of
§5.4 is a URI (checked in four groups); every reference of §5.4 is a URI-reference; the base
is an absolute-URI. -/
theorem normal_targets_are_URIs :
    normalExamples.all (fun (_, t) => isURI (S t)) = true := by decide +kernel
theorem abnormal_targets_are_URIs :
    abnormalExamples.all (fun (_, t) => isURI (S t)) = true := by decide +kernel
theorem normal_refs_are_references :
    normalExamples.all (fun (r, _) => isURIReference (S r)) = true := by decide +kernel
theorem abnormal_refs_are_references :
    abnormalExamples.all (fun (r, _) => isURIReference (S r)) = true ∧ baseOk base54 = true := by
  decide +kernel

/-- Erratum 4547 (held for document update) proposes "../../../g" = "http://a/../g"; the
algorithm of §5.2 as published gives "http://a/g", as §5.4.2 states. -/
theorem erratum_4547_not_algorithm :
    resolve true base54 (S "../../../g") ≠ S "http://a/../g" := by decide +kernel

/-- §5.2.3 first case: base with authority and empty path. -/
theorem merge_empty_base_path :
    resolve true (S "http://a") (S "g") = S "http://a/g" ∧
    resolve true (S "foo:") (S "g") = S "foo:g" := by decide +kernel

/-- §4.4: "The most frequent examples of same-document references are relative references that
are empty or include only the number sign ("#") separator followed by a fragment
identifier." -/
theorem same_document_examples :
    isSameDocument true base54 (S "") = true ∧ isSameDocument true base54 (S "#s") = true ∧
    isSameDocument true base54 (S "g") = false ∧ isSameDocument true base54 (S "?q#t") = true := by
  decide +kernel

/-- §5.1: the innermost defined layer wins, and a relative embedded base is made absolute
against the outer layers, its fragment stripped. -/
theorem establish_base_examples :
    establishBase true { embedded := some (S "../x/#f"), encapsulating := none,
                         retrieval := some (S "http://a/b/c/d"), appDefault := S "about:blank" }
      = S "http://a/b/x/" ∧
    establishBase true { embedded := none, encapsulating := none, retrieval := none,
                         appDefault := S "file:///home/" } = S "file:///home/" := by decide +kernel

/-- The pseudocode never changes a defined target fragment: `T.fragment = R.fragment`. -/
theorem transformCore_fragment (base R : URIRef) :
    (transformCore base R).fragment = R.fragment := by
  obtain ⟨sc, au, p, q, f⟩ := R
  cases sc with
  | some s => rfl
  | none =>
    cases au with
    | some a => rfl
    | none =>
      simp only [transformCore]
      by_cases h1 : p.isEmpty = true
      · simp [h1]
      · by_cases h2 : startsWith p (S "/") = true <;> simp [h1, h2]

theorem transform_fragment (strict : Bool) (base R : URIRef) :
    (transform strict base R).fragment = R.fragment := by
  unfold transform
  rw [transformCore_fragment]
  split <;> rfl

end Owl2Verify.SemWeb.Full.IriLang
