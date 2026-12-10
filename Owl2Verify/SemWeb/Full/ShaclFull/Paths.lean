import Owl2Verify.SemWeb.Full.ShaclFull.Rdf

/-!
  Owl2Verify.SemWeb.Full.ShaclFull.Paths

  SHACL 2017, Sec. 2.3.1 SHACL Property Paths: the syntax rules of well-formed SHACL property
  paths (2.3.1.1-2.3.1.7, the meta rule and the non-recursion rule), the path mapping
  path(p,G) to SPARQL 1.1 property paths (both as the text states it and with the evident
  base case added, see Observation O3), equivalence of paths, SPARQL surface syntax, and the
  evaluation of SPARQL property paths as SHACL uses it in Sec. 1.1 ("SELECT ?s ?o WHERE
  { ?s p' ?o }"), following SPARQL 1.1 Query Sec. 18.4 (ALP, nodes(G)).
-/

namespace Owl2Verify.SemWeb.Full.ShaclFull

/-- The subset of SPARQL 1.1 property paths that SHACL represents (2.3.1): "PredicatePath,
    InversePath, SequencePath, AlternativePath, ZeroOrMorePath, OneOrMorePath and
    ZeroOrOnePath". -/
inductive SPath where
  | pred (iri : Term)
  | inv (elt : SPath)
  | seq (elt1 elt2 : SPath)
  | alt (elt1 elt2 : SPath)
  | zeroOrMore (elt : SPath)
  | oneOrMore (elt : SPath)
  | zeroOrOne (elt : SPath)
deriving DecidableEq, Repr

/-- Triples of `G` with subject `p` (duplicate-free). -/
def triplesFrom (G : Graph) (p : Term) : List Triple := dedup (G.filter (fun t => t.s = p))

/-- The six single-triple path rules (2.3.1.3 - 2.3.1.7) by their predicate. -/
def pathPredicates : List String :=
  ["alternativePath", "inversePath", "zeroOrMorePath", "oneOrMorePath", "zeroOrOnePath"]

/-- Fuel for path syntax checks: the number of terms of the graph plus two (each nested
    check is on a blank node not yet on the current branch, or on an IRI, which stops). -/
def pathFuel (G : Graph) : Nat := (allTerms G).length + 2

/-- 2.3.1 "A node in an RDF graph is a well-formed SHACL property path p if it satisfies
    exactly one of the syntax rules in the following sub-sections.  A node p is not a
    well-formed SHACL property path if p is a blank node and any path mappings of p directly
    or transitively reference p."  `stk` holds the blank nodes on the current branch.
    The rules counted are:
    2.3.1.1 "A predicate path is an IRI."
    2.3.1.2 "A sequence path is a blank node that is a SHACL list with at least two members
            and each member is a well-formed SHACL property path."
    2.3.1.3 "An alternative path is a blank node that is the subject of exactly one triple in
            G. This triple has sh:alternativePath as predicate, L as object, and L is a SHACL
            list with at least two members and each member of L is a well-formed SHACL
            property path."
    2.3.1.4-7 "An inverse (zero-or-more, one-or-more, zero-or-one) path is a blank node that
            is the subject of exactly one triple in G. This triple has sh:inversePath
            (sh:zeroOrMorePath, sh:oneOrMorePath, sh:zeroOrOnePath) as predicate, and the
            object v is a well-formed SHACL property path." -/
def wfPathAux (G : Graph) : Nat → List Term → Term → Bool
  | 0, _, _ => false
  | f + 1, stk, p =>
    if p.isBlank && decide (p ∈ stk) then false else
    let sub := wfPathAux G f (p :: stk)
    let isPredicate := p.isIRI
    let isSequence := p.isBlank &&
      (match listMembers G p with
       | some ms => decide (ms.length ≥ 2) && ms.all sub
       | none => false)
    let single (q : String) (objOk : Term → Bool) : Bool := p.isBlank &&
      (match triplesFrom G p with
       | [t] => decide (t.p = sh q) && objOk t.o
       | _ => false)
    let isAlternative := single "alternativePath" (fun l =>
      match listMembers G l with
      | some ms => decide (ms.length ≥ 2) && ms.all sub
      | none => false)
    let rules := [isPredicate, isSequence, isAlternative, single "inversePath" sub,
                  single "zeroOrMorePath" sub, single "oneOrMorePath" sub, single "zeroOrOnePath" sub]
    (rules.filter id).length = 1

/-- 2.3.1 well-formed SHACL property path in `G`. -/
def wfPath (G : Graph) (p : Term) : Bool := wfPathAux G (pathFuel G) [] p

/-- Right-nested sequence of a non-empty list of mapped members: SequencePath with elt1 the
    first member and elt2 the mapping of the rest. -/
def seqOf : List SPath → Option SPath
  | [] => none
  | [x] => some x
  | x :: xs => (seqOf xs).map (SPath.seq x)

/-- Right-nested alternative: "AlternativePath with path(v1,G) as elt1 followed by an
    AlternativePath for v2 as elt2, ..., up to path(vn,G)". -/
def altOf : List SPath → Option SPath
  | [] => none
  | [x] => some x
  | x :: xs => (altOf xs).map (SPath.alt x)

/-- All-or-nothing map over a list. -/
def mapAll {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => match f x, mapAll f xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

/-- 2.3.1.1-2.3.1.7 path mapping path(p,G), with the base case of sequences read as the
    evident intent: path(p,G) for a sequence with members v1..vn is the SequencePath of
    path(v1,G) and the mapping of the remaining members (for n = 2 just path(v2,G)).
    Defined only on well-formed paths (`pathOf`). -/
def pathMapAux (G : Graph) : Nat → Term → Option SPath
  | 0, _ => none
  | f + 1, p =>
    if p.isIRI then some (.pred p)
    else match listMembers G p with
      | some ms =>
        if ms.length ≥ 2 then (mapAll (pathMapAux G f) ms).bind seqOf else none
      | none =>
        match triplesFrom G p with
        | [t] =>
          if t.p = sh "alternativePath" then
            match listMembers G t.o with
            | some ms => (mapAll (pathMapAux G f) ms).bind altOf
            | none => none
          else if t.p = sh "inversePath" then (pathMapAux G f t.o).map .inv
          else if t.p = sh "zeroOrMorePath" then (pathMapAux G f t.o).map .zeroOrMore
          else if t.p = sh "oneOrMorePath" then (pathMapAux G f t.o).map .oneOrMore
          else if t.p = sh "zeroOrOnePath" then (pathMapAux G f t.o).map .zeroOrOne
          else none
        | _ => none

/-- path(p,G) for a well-formed SHACL property path, `none` otherwise. -/
def pathOf (G : Graph) (p : Term) : Option SPath :=
  if wfPath G p then pathMapAux G (pathFuel G) p else none

/-- 2.3.1.2 read literally: "If p is a sequence path in G with list members v1, v2, ..., vn
    then path(p,G) is a SPARQL SequencePath of path(v1,G) as elt1, and the results of the
    path mapping of the list node of v2 as elt2."  The list node of v2 (the rdf:rest of p) is
    mapped as a SHACL property path; for n = 2 it is a one-member list, which is no SHACL
    property path, so the mapping is undefined (Observation O3, earlier audit SHACL-4).
    Only the sequence case differs from `pathMapAux`. -/
def pathMapLiteralAux (G : Graph) : Nat → Term → Option SPath
  | 0, _ => none
  | f + 1, p =>
    if p.isIRI then some (.pred p)
    else match listMembers G p with
      | some (v1 :: _ :: _) =>
        if wfPath G p then
          match values G p (rdf "rest") with
          | [rest] =>
            if wfPath G rest then
              match pathMapLiteralAux G f v1, pathMapLiteralAux G f rest with
              | some a, some b => some (.seq a b)
              | _, _ => none
            else none
          | _ => none
        else none
      | _ =>
        match triplesFrom G p with
        | [t] =>
          if t.p = sh "alternativePath" then
            match listMembers G t.o with
            | some ms => (mapAll (pathMapLiteralAux G f) ms).bind altOf
            | none => none
          else if t.p = sh "inversePath" then (pathMapLiteralAux G f t.o).map .inv
          else if t.p = sh "zeroOrMorePath" then (pathMapLiteralAux G f t.o).map .zeroOrMore
          else if t.p = sh "oneOrMorePath" then (pathMapLiteralAux G f t.o).map .oneOrMore
          else if t.p = sh "zeroOrOnePath" then (pathMapLiteralAux G f t.o).map .zeroOrOne
          else none
        | _ => none

def pathMapLiteral (G : Graph) (p : Term) : Option SPath := pathMapLiteralAux G (pathFuel G) p

/-- 2.3.1 "Two SHACL property paths are considered equivalent paths when they map to the exact
    same SPARQL property paths." -/
def equivalentPaths (G₁ : Graph) (p₁ : Term) (G₂ : Graph) (p₂ : Term) : Bool :=
  match pathOf G₁ p₁, pathOf G₂ p₂ with
  | some a, some b => decide (a = b)
  | _, _ => false

/-- SPARQL 1.1 surface syntax of a property path (used for $PATH substitution, 5.3 / 6.3:
    "a valid SPARQL surface syntax string of the SHACL property path"). -/
def SPath.toSparql : SPath → String
  | .pred (.iri s) => "<" ++ s ++ ">"
  | .pred _ => "<>"
  | .inv e => "^(" ++ e.toSparql ++ ")"
  | .seq a b => "(" ++ a.toSparql ++ "/" ++ b.toSparql ++ ")"
  | .alt a b => "(" ++ a.toSparql ++ "|" ++ b.toSparql ++ ")"
  | .zeroOrMore e => "(" ++ e.toSparql ++ ")*"
  | .oneOrMore e => "(" ++ e.toSparql ++ ")+"
  | .zeroOrOne e => "(" ++ e.toSparql ++ ")?"

/-! ## Evaluation of SPARQL property paths (SPARQL 1.1 Query 18.4) -/

/-- Rounds for closure computations: number of graph nodes plus two. -/
def closureRounds (G : Graph) : Nat := (nodes G).length + 2

mutual
/-- SPARQL 1.1 18.4 eval(Path(x:term, P, ?y)): objects reachable from a constant start. -/
def evalFrom (G : Graph) : SPath → Term → List Term
  | .pred p, x => values G x p
  | .inv e, x => evalTo G e x
  | .seq a b, x => dedup ((evalFrom G a x).flatMap (evalFrom G b))
  | .alt a b, x => dedup (evalFrom G a x ++ evalFrom G b x)
  | .zeroOrMore e, x => reachRounds (evalFrom G e) (closureRounds G) [x]
  | .oneOrMore e, x => reachRounds (evalFrom G e) (closureRounds G) (evalFrom G e x)
  | .zeroOrOne e, x => dedup (x :: evalFrom G e x)
/-- SPARQL 1.1 18.4 eval(Path(?x, P, y:term)): subjects reaching a constant end. -/
def evalTo (G : Graph) : SPath → Term → List Term
  | .pred p, y => subjectsOf G p y
  | .inv e, y => evalFrom G e y
  | .seq a b, y => dedup ((evalTo G b y).flatMap (evalTo G a))
  | .alt a b, y => dedup (evalTo G a y ++ evalTo G b y)
  | .zeroOrMore e, y => reachRounds (evalTo G e) (closureRounds G) [y]
  | .oneOrMore e, y => reachRounds (evalTo G e) (closureRounds G) (evalTo G e y)
  | .zeroOrOne e, y => dedup (y :: evalTo G e y)
end

/-- SPARQL 1.1 18.4 with both ends variables, eval(Path(?x, P, ?y)): the solution pairs.
    Zero-length paths range over "xn in nodes(G)" (the subjects and objects of G):
    ZeroOrMorePath: { (xn, yn) | xn in nodes(G), yn in ALP(xn, P) };
    OneOrMorePath: one or more steps; ZeroOrOnePath: { (xn, xn) | xn in nodes(G) } ∪
    eval(?x, P, ?y). -/
def evalPairs (G : Graph) : SPath → List (Term × Term)
  | .pred p => dedup ((G.filter (fun t => t.p = p)).map (fun t => (t.s, t.o)))
  | .inv e => (evalPairs G e).map (fun q => (q.2, q.1))
  | .seq a b =>
    let A := evalPairs G a
    let B := evalPairs G b
    dedup (A.flatMap (fun q => (B.filter (fun r => r.1 = q.2)).map (fun r => (q.1, r.2))))
  | .alt a b => dedup (evalPairs G a ++ evalPairs G b)
  | .zeroOrMore e => (nodes G).flatMap (fun t => (evalFrom G (.zeroOrMore e) t).map (fun y => (t, y)))
  | .oneOrMore e => (nodes G).flatMap (fun t => (evalFrom G (.oneOrMore e) t).map (fun y => (t, y)))
  | .zeroOrOne e => dedup ((nodes G).map (fun t => (t, t)) ++ evalPairs G e)

/-- 1.1 "An RDF term n has value v for SPARQL property path expression p in an RDF graph G if
    there is a solution mapping in the result of the SPARQL query SELECT ?s ?o WHERE { ?s p'
    ?o } on G that binds ?s to n and ?o to v."  The values of `n` for path `P`. -/
def pathValues (G : Graph) (P : SPath) (n : Term) : List Term :=
  dedup (((evalPairs G P).filter (fun q => q.1 = n)).map (·.2))

end Owl2Verify.SemWeb.Full.ShaclFull
