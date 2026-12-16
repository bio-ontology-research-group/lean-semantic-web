import Owl2Verify.SemWeb.Full.Nanopub.Guidelines
/-!
  Owl2Verify.SemWeb.Full.Nanopub.Trusty

  Trusty URI Specification, Version 1 (Tobias Kuhn, 23 February 2015,
  http://trustyuri.net/spec/v1.FADQoZWcYugekAb4jW-Zm3_5Cd9tmkkYEV0bxK2fLSKao.md), as far as
  nanopublications use it, and Nanopublication Guidelines §7 (Integrity Key):

  * Basics: Definition 1 (Base64 characters), Definition 2 (artifact code, module identifier,
    data part, hash part), Definition 3 (potential trusty URI), Definition 4 (verified trusty
    URI), file extensions and trusty files;
  * Module FA (bytes), Module RA (sets of named graphs: preprocessing, the nine ordering rules,
    the serialisation, escaping), Module RB (one graph);
  * Guidelines §7: a trusty URI as integrity key of a nanopublication.

  SHA-256 is a parameter (`Sha256`): a function from byte sequences to numbers below 2^256. The
  canonicalisation of language tags is a parameter too (`canonLang`).
-/

namespace Owl2Verify.SemWeb.Full.Nanopub

/-! ## Basics -/

/-- Definition 1. "Every character that is a standard ASCII letter (`A-Z` or `a-z`), a digit
(`0-9`), a hyphen (`-`), or an underscore (`_`) is called a Base64 character, representing in
this order the numbers from 0 to 63. There are no other Base64 characters." -/
def base64Value (c : Char) : Option Nat :=
  let n := c.toNat
  if 65 ≤ n ∧ n ≤ 90 then some (n - 65)
  else if 97 ≤ n ∧ n ≤ 122 then some (n - 97 + 26)
  else if 48 ≤ n ∧ n ≤ 57 then some (n - 48 + 52)
  else if c = '-' then some 62
  else if c = '_' then some 63
  else none

/-- Definition 1: is `c` a Base64 character? -/
def isBase64 (c : Char) : Bool := (base64Value c).isSome

/-- The Base64 character for a number below 64 (inverse of `base64Value`). -/
def base64Char (n : Nat) : Char :=
  if n < 26 then Char.ofNat (65 + n)
  else if n < 52 then Char.ofNat (97 + n - 26)
  else if n < 62 then Char.ofNat (48 + n - 52)
  else if n = 62 then '-' else '_'

theorem base64Value_char (n : Nat) (h : n < 64) : base64Value (base64Char n) = some n := by
  have : ∀ k : Fin 64, base64Value (base64Char k.val) = some k.val := by decide
  exact this ⟨n, h⟩

/-- `k` Base64 digits of `n`, most significant first. -/
def base64Digits (n : Nat) : Nat → Str
  | 0 => []
  | k + 1 => base64Digits (n / 64) k ++ [base64Char (n % 64)]

/-- The number denoted by a string of Base64 characters (most significant first). -/
def base64Decode : Str → Option Nat
  | s => s.foldl (fun acc c => acc.bind fun a => (base64Value c).map fun v => a * 64 + v) (some 0)

/-- Definition 2: the trailing Base64 characters of a URI ("The sequence of characters following
the last non-Base64 character is called the artifact code"). -/
def artifactCode (u : IRI) : Str := (u.reverse.takeWhile isBase64).reverse

/-- Definition 2: "The first two characters of the artifact code are called the module
identifier." -/
def moduleId (u : IRI) : Str := (artifactCode u).take 2

/-- Definition 2: "The sequence of characters following the module identifier is called data
part". -/
def dataPart (u : IRI) : Str := (artifactCode u).drop 2

/-- Definition 2: "Every trusty URI ends with at least 25 Base64 characters." -/
abbrev HasTrustyShape (u : IRI) : Prop := 25 ≤ (artifactCode u).length

/-- The three modules of version 1 ("There are currently three modules available: FA, RA, and
RB"). -/
inductive Module where
  | FA | RA | RB
  deriving DecidableEq, Repr

/-- The module identifier of each module. -/
def Module.id : Module → Str
  | .FA => npcs% "FA"
  | .RA => npcs% "RA"
  | .RB => npcs% "RB"

/-- "a module identifier matching a defined module". -/
def moduleOf (s : Str) : Option Module :=
  if s = Module.FA.id then some .FA
  else if s = Module.RA.id then some .RA
  else if s = Module.RB.id then some .RB
  else none

/-- Length of the data part for each module (all three: "The resulting 43 characters make up the
data part"). -/
def Module.dataLength : Module → Nat
  | _ => 43

/-- Definition 2: the data part "is identical to or contains a hash part". For the three modules
of version 1 the hash part is the whole data part. -/
def hashPart (u : IRI) : Str := dataPart u

/-- Definition 3. "Every URI that could be a trusty URI according to the restrictions of
Definition 2 with a module identifier matching a defined module and with a data part that is
consistent with the structural restrictions of the given module (in particular with respect to
its length) is called a potential trusty URI." URI syntax is the parameter `validURI`. -/
def PotentialTrusty (validURI : IRI → Bool) (u : IRI) : Prop :=
  validURI u = true ∧ HasTrustyShape u ∧
    ∃ m, moduleOf (moduleId u) = some m ∧ (dataPart u).length = m.dataLength

/-- Executable form of Definition 3. -/
def potentialB (v : IRI → Bool) (u : IRI) : Bool :=
  v u && decide (HasTrustyShape u) &&
    match moduleOf (moduleId u) with
    | some m => decide ((dataPart u).length = m.dataLength)
    | none => false

theorem potentialB_iff (v : IRI → Bool) (u : IRI) : potentialB v u = true ↔ PotentialTrusty v u := by
  unfold potentialB PotentialTrusty
  cases moduleOf (moduleId u) <;> simp [and_assoc]

instance (v : IRI → Bool) (u : IRI) : Decidable (PotentialTrusty v u) :=
  decidable_of_iff _ (potentialB_iff v u)

/-- SHA-256 [FIPS PUB 180-4], a parameter: a function from byte sequences (numbers below 256) to
256-bit values, read as numbers below 2^256 (big-endian). -/
structure Sha256 where
  hash : List Nat → Nat
  lt : ∀ b, hash b < 2 ^ 256

/-- Module FA: "Two zero-bits are appended to the resulting hash value, and then transformed to
Base64 notation as defined above. The resulting 43 characters make up the data part". 256 + 2
bits make 43 Base64 digits. -/
def hashToData (h : Nat) : Str := base64Digits (h * 4) 43

theorem hashToData_length (h : Nat) : (hashToData h).length = 43 := by
  have : ∀ n k, (base64Digits n k).length = k := by
    intro n k; induction k generalizing n with
    | zero => rfl
    | succ k ih => simp [base64Digits, ih]
  exact this _ _

/-! ## Module FA -/

/-- Module FA: "A hash value is calculated using SHA-256 on the content of the file in byte
representation. The file name and other metadata are not considered." -/
def dataFA (sha : Sha256) (bytes : List Nat) : Str := hashToData (sha.hash bytes)

/-! ## Module RA -/

/-- Module RA: "Blank nodes are not supported"; subjects, predicates and graph names are URIs
(a triple without a named graph has graph `none`); objects are URIs or literals. -/
def raSupported (q : Quad) : Bool :=
  (match q.s with | .iri _ => true | _ => false) &&
  (match q.p with | .iri _ => true | _ => false) &&
  (match q.o with | .bnode _ => false | _ => true)

/-- "all occurrences of the given artifact code in the URIs have to be replaced by a blank
character in a preprocessing step" (blank character read as the space U+0020). -/
def preprocess (code : Str) (u : IRI) : Str := replaceAll code [' '] u

/-- "RDF triples without a named graph are considered to belong to a special named graph
represented with the empty string." -/
def graphStr (code : Str) : Option IRI → Str
  | none => []
  | some g => preprocess code g

/-- The preprocessed URI string of a term (used for subjects, predicates and URI objects; terms
that are not URIs do not occur in supported data). -/
def termStr (code : Str) : Term → Str
  | .iri u => preprocess code u
  | _ => []

def Term.isLit : Term → Bool
  | .lit _ => true
  | _ => false

/-- The comparison of two triples, "the first applicable rule of the following list", with
`canonLang` the canonicalisation of language tags. `.lt` means the first argument comes first. -/
def cmpQuad (canonLang : Str → Str) (code : Str) (a b : Quad) : Ordering :=
  -- 1. graph URIs
  let c1 := cmpStr (graphStr code a.g) (graphStr code b.g)
  if c1 ≠ .eq then c1 else
  -- 2. subject URIs
  let c2 := cmpStr (termStr code a.s) (termStr code b.s)
  if c2 ≠ .eq then c2 else
  -- 3. predicate URIs
  let c3 := cmpStr (termStr code a.p) (termStr code b.p)
  if c3 ≠ .eq then c3 else
  match a.o, b.o with
  -- 4. "If one has a literal as object and the other has a non-literal, the triple with the
  --    non-literal as object is first."
  | .lit _, .iri _ => .gt
  | .iri _, .lit _ => .lt
  -- 5. "If both have a URI as object, the triple with the lexicographically smaller
  --    preprocessed object URI is first."
  | .iri u, .iri w => cmpStr (preprocess code u) (preprocess code w)
  | .lit l, .lit m =>
    -- 6. literal labels
    let c6 := cmpStr l.label m.label
    if c6 ≠ .eq then c6 else
    match l, m with
    -- 7. "If one of the object literals has a datatype identifier and the other does not, the
    --    triple without a datatype identifier is first."
    | .typed _ _, .langTagged _ _ => .gt
    | .langTagged _ _, .typed _ _ => .lt
    -- 8. language identifier present in one only: cannot arise after rule 7 in this model.
    -- 9. "The triple with the lexicographically smaller datatype or language identifier is
    --    first."
    | .typed _ d, .typed _ e => cmpStr (preprocess code d) (preprocess code e)
    | .langTagged _ x, .langTagged _ y => cmpStr (canonLang x) (canonLang y)
  | _, _ => .eq

/-- Insert into a list sorted by `cmp`. -/
def insertBy (cmp : Quad → Quad → Ordering) (q : Quad) : List Quad → List Quad
  | [] => [q]
  | r :: rs => if cmp q r = .gt then r :: insertBy cmp q rs else q :: r :: rs

/-- Insertion sort. -/
def sortBy (cmp : Quad → Quad → Ordering) : List Quad → List Quad
  | [] => []
  | q :: qs => insertBy cmp q (sortBy cmp qs)

theorem insertBy_length (cmp : Quad → Quad → Ordering) (q : Quad) (l : List Quad) :
    (insertBy cmp q l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons r rs ih => unfold insertBy; split <;> simp [ih]

theorem sortBy_length (cmp : Quad → Quad → Ordering) (l : List Quad) :
    (sortBy cmp l).length = l.length := by
  induction l with
  | nil => rfl
  | cons q qs ih => simp [sortBy, insertBy_length, ih]

theorem mem_insertBy (cmp : Quad → Quad → Ordering) (q x : Quad) (l : List Quad) :
    x ∈ insertBy cmp q l ↔ x = q ∨ x ∈ l := by
  induction l with
  | nil => simp [insertBy]
  | cons r rs ih =>
    unfold insertBy; split
    · simp [ih]; constructor <;> (intro h; rcases h with h | h | h <;> simp [h])
    · simp

theorem mem_sortBy (cmp : Quad → Quad → Ordering) (x : Quad) (l : List Quad) :
    x ∈ sortBy cmp l ↔ x ∈ l := by
  induction l with
  | nil => simp [sortBy]
  | cons q qs ih => simp [sortBy, mem_insertBy, ih]

/-- "It is furthermore assumed that the data is a set of named RDF graphs": repeated quads are
removed (keeping the first). -/
def dedup : List Quad → List Quad
  | [] => []
  | q :: qs => q :: (dedup qs).filter (fun r => decide (r ≠ q))

/-- "Literal strings are escaped by replacing `\` by `\\` and newline characters by `\n`." -/
def escapeLit : Str → Str
  | [] => []
  | '\\' :: cs => '\\' :: '\\' :: escapeLit cs
  | '\n' :: cs => '\\' :: 'n' :: escapeLit cs
  | c :: cs => c :: escapeLit cs

/-- Serialisation of an object: URIs as their preprocessed string; "Literals without a language
tag are serialized as a circumflex character (`^`) followed by the datatype URI ..., a blank
space, and the escaped literal string. ... Literals with a language tag are serialized as an
at-sign `@` followed by the canonicalized language string, a blank space, and the escaped
literal string." -/
def objStr (canonLang : Str → Str) (code : Str) : Term → Str
  | .iri u => preprocess code u
  | .lit (.typed l d) => '^' :: preprocess code d ++ ' ' :: escapeLit l
  | .lit (.langTagged l t) => '@' :: canonLang t ++ ' ' :: escapeLit l
  | .bnode _ => []

/-- "For each triple, the serialization of its graph, its subject, its predicate, and its object
are added to the end of s, in this order and with a newline character at the end of each of the
four." -/
def quadStr (canonLang : Str → Str) (code : Str) (q : Quad) : Str :=
  graphStr code q.g ++ ['\n'] ++ termStr code q.s ++ ['\n'] ++ termStr code q.p ++ ['\n'] ++
    objStr canonLang code q.o ++ ['\n']

/-- The sequence of Unicode characters `s` for a set of quads and an artifact code; `none` when
the data contains blank nodes ("not supported"). -/
def raString (canonLang : Str → Str) (code : Str) (Q : List Quad) : Option Str :=
  if Q.all raSupported then
    some ((sortBy (cmpQuad canonLang code) (dedup Q)).flatMap (quadStr canonLang code))
  else none

/-- Module RA hash data: "a SHA-256 hash is generated for s in UTF-8 encoding, two zero-bits are
appended, and the result is transformed to Base64 notation." -/
def dataRA (sha : Sha256) (canonLang : Str → Str) (code : Str) (Q : List Quad) : Option Str :=
  (raString canonLang code Q).map fun s => hashToData (sha.hash (utf8 s))

/-- ASCII lower-casing, the language-tag canonicalisation used by the reference implementations
(an instance of the parameter; BCP 47 canonical form is not modelled). -/
def asciiLower (s : Str) : Str :=
  s.map fun c => if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then Char.ofNat (c.toNat + 32) else c

/-! ## Definition 4 and Module RB -/

/-- Digital artifacts: the byte content of a file (module FA) or RDF content (modules RA, RB). -/
inductive Artifact where
  | file (bytes : List Nat)
  | rdf (Q : List Quad)

/-- The hash value a module returns for an artifact, as its 43-character encoding (Module RB:
"identical to the procedure described above, with the only restriction being that all triples
have the trusty URI of the given resource as their graph URI"). -/
def moduleData (sha : Sha256) (canonLang : Str → Str) (u : IRI) : Module → Artifact → Option Str
  | .FA, .file b => some (dataFA sha b)
  | .RA, .rdf Q => dataRA sha canonLang (artifactCode u) Q
  | .RB, .rdf Q => if Q.all (fun q => q.g == some u) then dataRA sha canonLang (artifactCode u) Q else none
  | _, _ => none

/-- Definition 4. "Given a potential trusty URI and a digital artifact, if the identifier part
refers to an module that returns a hash value for the digital artifact that is identical to the
one encoded in the hash part, then the potential trusty URI is a verified trusty URI and the
digital artifact is its verified content." -/
def VerifiedTrusty (validURI : IRI → Bool) (sha : Sha256) (canonLang : Str → Str) (u : IRI)
    (a : Artifact) : Prop :=
  PotentialTrusty validURI u ∧
    ∃ m, moduleOf (moduleId u) = some m ∧ moduleData sha canonLang u m a = some (hashPart u)

/-- Executable form of Definition 4. -/
def verifiedB (validURI : IRI → Bool) (sha : Sha256) (canonLang : Str → Str) (u : IRI)
    (a : Artifact) : Bool :=
  decide (PotentialTrusty validURI u) &&
    match moduleOf (moduleId u) with
    | some m => moduleData sha canonLang u m a == some (hashPart u)
    | none => false

theorem verifiedB_iff (v : IRI → Bool) (sha : Sha256) (cl : Str → Str) (u : IRI) (a : Artifact) :
    verifiedB v sha cl u a = true ↔ VerifiedTrusty v sha cl u a := by
  unfold verifiedB VerifiedTrusty
  cases h : moduleOf (moduleId u) <;> simp

/-- "For convenience reasons, we can append a file extension like `.txt` or `.nq` to trusty
URIs. ... it is easy to strip the extension": remove a final `.ext` (ext made of Base64
characters) when what remains has the shape of a trusty URI. -/
def stripExtension (u : IRI) : IRI :=
  let ext := u.reverse.takeWhile isBase64
  let rest := u.reverse.drop ext.length
  match rest with
  | '.' :: r => if 25 ≤ (artifactCode r.reverse).length then r.reverse else u
  | _ => u

/-- "When adding such a suffix to a URI, it has to be made sure that it is preceded by a
non-Base64 character, such as a dot (`.`), a slash (`/`), or a hash sign (`#`). This applies to
all modules." -/
def SuffixPrecondition (base : IRI) : Prop :=
  match base.reverse with
  | c :: _ => isBase64 c = false
  | [] => False

/-- Append an artifact code to a base URI. -/
def appendCode (base : IRI) (m : Module) (data : Str) : IRI := base ++ m.id ++ data

private theorem takeWhile_append_all (p : Char → Bool) (xs ys : List Char)
    (h : ∀ x ∈ xs, p x = true) : (xs ++ ys).takeWhile p = xs ++ ys.takeWhile p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.takeWhile_cons, h x (by simp), ite_true]
    rw [ih (fun y hy => h y (by simp [hy]))]

/-- When the precondition holds and the appended characters are Base64 characters, the
artifact code of the result is exactly the appended suffix. -/
theorem artifactCode_append (base : IRI) (m : Module) (data : Str)
    (hb : SuffixPrecondition base) (hd : data.all isBase64 = true) :
    artifactCode (appendCode base m data) = m.id ++ data := by
  have hm : (m.id ++ data).all isBase64 = true := by
    cases m <;> simp [Module.id, hd] <;> decide
  unfold artifactCode appendCode
  rw [List.append_assoc]
  generalize m.id ++ data = c at hm ⊢
  unfold SuffixPrecondition at hb
  rw [List.reverse_append]
  cases hr : base.reverse with
  | nil => rw [hr] at hb; exact hb.elim
  | cons x r =>
    rw [hr] at hb
    simp only at hb
    rw [takeWhile_append_all _ _ _ (fun y hy => List.all_eq_true.mp hm y (List.mem_reverse.mp hy))]
    simp [hb]

/-- Trusty files: "the name of such a file could therefore be: r1.RAcbjc....nq" — a file name
that is a trusty URI's last segment plus an extension. -/
abbrev IsTrustyFileName (name : Str) : Prop := HasTrustyShape (stripExtension name)

/-! ## Guidelines §7 Integrity Key -/

/-- Guidelines §7: "Trusty URIs are the recommended way of assigning integrity keys to
nanopublications": the nanopublication URI [N] is a verified trusty URI (module RA) of the whole
quad set. -/
def HasTrustyIntegrityKey (validURI : IRI → Bool) (sha : Sha256) (canonLang : Str → Str)
    (Q : QuadSet) (x : Ids) : Prop :=
  moduleOf (moduleId x.N) = some .RA ∧ VerifiedTrusty validURI sha canonLang x.N (.rdf Q)

/-- Guidelines §7, the purpose of the key: "an identifier that can be used to check if a
nanopublication has changed". Two quad sets with the same `s` string have the same key; this
is the direction that holds without assumptions on SHA-256 (the other direction needs
collision resistance, which is not assumed). -/
theorem integrity_same_string (v : IRI → Bool) (sha : Sha256) (cl : Str → Str) (x : Ids)
    (Q Q' : QuadSet) (hs : raString cl (artifactCode x.N) Q = raString cl (artifactCode x.N) Q')
    (h : HasTrustyIntegrityKey v sha cl Q x) : HasTrustyIntegrityKey v sha cl Q' x := by
  obtain ⟨hm, hp, m, hm', hd⟩ := h
  refine ⟨hm, hp, m, hm', ?_⟩
  rw [hm] at hm'; cases hm'
  simpa [moduleData, dataRA, hs] using hd

/-! ## Remaining Trusty URI rows -/

/-- Module RA, rule 7: "If one of the object literals has a datatype identifier and the other
does not, the triple without a datatype identifier is first" (language-tagged literals have no
datatype identifier, Observation 13). `none` = the rule does not apply. -/
def rule7 : Literal → Literal → Option Ordering
  | .typed _ _, .langTagged _ _ => some .gt
  | .langTagged _ _, .typed _ _ => some .lt
  | _, _ => none

/-- Module RA, rule 8: "If one of the object literals has a language identifier and the other
does not, the triple without a language identifier is first." -/
def rule8 : Literal → Literal → Option Ordering
  | .typed _ _, .langTagged _ _ => some .lt
  | .langTagged _ _, .typed _ _ => some .gt
  | _, _ => none

/-- Rule 8 applies exactly when rule 7 does, and the two give opposite orders; since rule 7 is
tried first, rule 8 never decides (Observation 13). -/
theorem rule8_never_decides (l m : Literal) :
    (rule8 l m).isSome = (rule7 l m).isSome ∧
    ∀ o, rule7 l m = some o → rule8 l m = some o.swap := by
  cases l <;> cases m <;> simp [rule7, rule8, Ordering.swap]

/-- Module RA, "Blank nodes are not supported and have to be skolemized in the same way when a
trusty URI is produced": a blank node is replaced by the URI `sk b`; the skolemisation `sk` is an
argument (the document does not fix it, only that producer and verifier use the same one). -/
def skolemTerm (sk : Str → IRI) : Term → Term
  | .bnode b => .iri (sk b)
  | t => t

def skolemQuad (sk : Str → IRI) (q : Quad) : Quad :=
  { q with s := skolemTerm sk q.s, p := skolemTerm sk q.p, o := skolemTerm sk q.o }

/-- Module RA hash data of data with blank nodes, after skolemisation. -/
def dataRASkolem (sha : Sha256) (canonLang : Str → Str) (code : Str) (sk : Str → IRI)
    (Q : List Quad) : Option Str :=
  dataRA sha canonLang code (Q.map (skolemQuad sk))

/-- After skolemisation no blank node is left in any supported position. -/
theorem skolem_supported (sk : Str → IRI) (q : Quad) (hs : ∀ l, q.s ≠ .lit l)
    (hp : ∀ l, q.p ≠ .lit l) : raSupported (skolemQuad sk q) = true := by
  rcases q with ⟨s, p, o, g⟩
  cases s <;> cases p <;> cases o <;> simp_all [raSupported, skolemQuad, skolemTerm]

/-- Guidelines §7: the key detects a change.  The hash is a parameter; its collision resistance
(on the composite that maps a string to the data part) is the hypothesis `hcr`.  Two quad sets
whose `s` strings differ get different data parts, so a nanopublication whose content changed
(up to the order and repetition that `s` ignores) no longer verifies against its key. -/
def CollisionFree (sha : Sha256) : Prop :=
  ∀ s t : Str, hashToData (sha.hash (utf8 s)) = hashToData (sha.hash (utf8 t)) → s = t

theorem integrity_detects_change (sha : Sha256) (cl : Str → Str) (code : Str)
    (hcr : CollisionFree sha) (Q Q' : List Quad) (s s' : Str)
    (h : raString cl code Q = some s) (h' : raString cl code Q' = some s') (hne : s ≠ s') :
    dataRA sha cl code Q ≠ dataRA sha cl code Q' := by
  simp only [dataRA, h, h', Option.map_some]
  intro heq; exact hne (hcr _ _ (Option.some.inj heq))

end Owl2Verify.SemWeb.Full.Nanopub
