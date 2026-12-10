# RIF (BLD, Core, PRD, FLD, SWC, DTB) and SWRL: audit of translation observations

## Summary

80 observations (BLD/Core 12 = NRULE-1..12, PRD 13 = NRULE-13..25, FLD/SWC 15 = NRULE-26..40, DTB 20 = NRULE-41..60, SWRL 20 = NRULE-61..80).
Verdicts: CONFIRMED-NORMATIVE 6, CONFIRMED-NARROW 65, KNOWN 1, ALREADY AUDITED 6, REFUTED 2.
Impact (Part B run only where an implementation exists): DIVERGENT-CONSTRUCTED 3, FOLLOWS-TEXT 2, UNIFORM-REPAIR 2, NOT-TESTED for the other normative ones (no RIF consumer runs today), and not applicable for editorial items.
WRONG-OR-DIVERGENT-REAL: 0.

What matters most:
1. NRULE-1 (lists are not base terms): the normative English definition forbids lists as arguments and in equalities, but the normative XML schema accepts them (validated here) and the WG's own approved tests and DTB built-ins use them. Real, harmless, clear repair.
2. NRULE-14 (PRD 2.2.1 matching lets the substitution bind a variable that the formula quantifies): literally `Not(Exists ?x p(?x))` holds in {p(john)}, contradicting Appendix 12. No PRD engine to run; production engines (CLIPS, Drools) behave as Appendix 12.
3. NRULE-28/29 (FLD aggregates lose multiplicity; remote terms ignore outer quantifiers) and NRULE-41 (rdf:PlainLiteral identifier given as `#text`) are real defects in normative text; FLD aggregates and remote terms have no implementation. For `#text`, the WG tests and the riftr source use `#PlainLiteral`.
4. SWRL: the unsafe-rule example (5.1-5) shows three different tool behaviours (NRULE-67).
PRD O3 (NRULE-15) is weaker than rated: three production engines all split an `or` rule per disjunct, as 4.2.2 normalisation says.

## Table

Verdict key: N = CONFIRMED-NORMATIVE, W = CONFIRMED-NARROW, K = KNOWN, A = ALREADY AUDITED, R = REFUTED. Impact "n/a" = editorial, no Part B; "NT" = NOT-TESTED.

| Id | Spec, section | Statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NRULE-1 | BLD 2.2 | base terms exclude lists, yet examples, XSD, DTB use lists as arguments and in `=` | N | none found | NT (XSD validated: accepts) |
| NRULE-2 | BLD 2.3 | variable-free External facts allowed by item 7, forbidden by EBNF | W (EBNF informative) | none | n/a |
| NRULE-3 | BLD 6.1 | claim that signatures keep a symbol from being both external and plain | W (not checked in depth) | none | n/a |
| NRULE-4 | Core 2.6 | UNITERM production has an unbalanced parenthesis | W typo (informative EBNF; BLD copy is fine) | none | n/a |
| NRULE-5 | BLD 3.x | `?X[n]/s[1]` index typos | W typo | none | n/a |
| NRULE-6 | BLD 3.5 | renaming typed on documents, applied to groups | W | none | n/a |
| NRULE-7 | BLD 3.2 | I_external may leave D_ind while I_= is typed on D_ind | W | none | n/a |
| NRULE-8 | BLD 3.6 | example rule without Forall (confirmed in the text) | W typo | none | n/a |
| NRULE-9 | Core 6.1 | constants never "bound" | A (rif.md, rejected candidates) | | n/a |
| NRULE-10 | Core 6.2 | index slip p[i]=b | A (rif.md, rejected candidates) | | n/a |
| NRULE-11 | Core 5/6 | safeness required of documents, undefined for queries | W | none | n/a |
| NRULE-12 | BLD 2.5 | annotation ids and contexts | W | none | n/a |
| NRULE-13 | PRD 4.2.3 ex. 4.4 | lastPicked value 1 vs 2 | W (example) | none | n/a |
| NRULE-14 | PRD 2.2.1/2.2.2 | substitution may bind a quantified variable | N | none found | NT; analogue engines follow Appendix 12 |
| NRULE-15 | PRD 4.2.2 | Or-rule "operationally equivalent" to split rules | W | none | FOLLOWS-TEXT (normalisation) |
| NRULE-16 | PRD 3.1.2 | variable only in a frame binding is in no Var set | W | none | n/a |
| NRULE-17 | PRD 3.1.3 | b < b for frame binding | W | none | n/a |
| NRULE-18 | PRD 4.2.3 | New() freshness | W | none | n/a |
| NRULE-19 | PRD Retract | defined only for constants | W | none | n/a |
| NRULE-20 | PRD 4.1.3 | "occurs as an argument", constants never bound | A (rif.md, boundness of constants) | | n/a |
| NRULE-21 | PRD 4.2.3 | strategies of nested groups ignored | W | none | n/a |
| NRULE-22 | PRD 8.3 | schema vs text on `items`, empty And | W | none | n/a |
| NRULE-23 | PRD | recency named inversely | R (no defect, observation itself says consistent) | | n/a |
| NRULE-24 | PRD 2.2.2 | `##` transitivity on constants only | W | none | n/a |
| NRULE-25 | PRD erratum 13 | action variable with no matching frame value | K (first-edition errata, erratum 13 left it open) | https://www.w3.org/2005/rules/wiki/Errata_First_Edition | n/a |
| NRULE-26 | FLD 2.4 | `:- ψ` vs two-argument rule signature | W | none | n/a |
| NRULE-27 | FLD 2.4/3.4 | `f()` positional and named | W | none | n/a |
| NRULE-28 | FLD 3.4 | Sbag cannot have repeats because S is a set | N | none found | NT |
| NRULE-29 | FLD 3.7 | remote term evaluated under J's own variable assignment | N | none found | NT |
| NRULE-30 | FLD 3.7 | "same meaning in all structures" | W | none | n/a |
| NRULE-31 | FLD 3.7 | renaming not injective | W | none | n/a |
| NRULE-32 | FLD 3.9 | entailment "intended for which formula" | W editorial | none | n/a |
| NRULE-33 | FLD 9 | "minimal" with non-strict order | W | none | n/a |
| NRULE-34 | FLD misc | typos (Itrue, http:cde, ...) | W typo | none | n/a |
| NRULE-35 | FLD 3.6 | "rule implications always two-valued" | W | none | n/a |
| NRULE-36 | SWC 5 vs 5.2 | OWL Direct "must" vs highest profile | W | none | NT |
| NRULE-37 | SWC 3.2.1.3 cond. 10 | `rdf:first` forced functional on list nodes | W (list-safe restriction in conformance) | none | NT |
| NRULE-38 | SWC 9.1.1 | plain literals vs xs:string | W | none | n/a |
| NRULE-39 | SWC 9.1.3 | RSimple omitted | A (rif.md) | | n/a |
| NRULE-40 | SWC 9.2.2.2 | proof cites missing conditions | W editorial | none | n/a |
| NRULE-41 | DTB 2.1 | rdf:PlainLiteral given as `...ns#text` | N | none found | UNIFORM-REPAIR (read, not run) |
| NRULE-42 | DTB 4.3 | `is-literal-not-String` vs `-string` | W typo | none | n/a |
| NRULE-43 | DTB 4.5.1 | "outside" missing | W typo | none | n/a |
| NRULE-44 | DTB 4.6.1.1 | numeric-mod mapping says fn:not | W typo | none | n/a |
| NRULE-45 | DTB 4.7 | schema name typos | W typo | none | n/a |
| NRULE-46 | DTB 4.9.2 | time-not-equal domain text | W typo | none | n/a |
| NRULE-47 | DTB 4.8.2.24 | duration-equal for not-equal | W typo | none | n/a |
| NRULE-48 | DTB 4.8.2.26/28 | or-equal names | W typo | none | n/a |
| NRULE-49 | DTB 4.5.1/4.8 | conformance bounds only by reference to XSD 5.4 | W | none | n/a |
| NRULE-50 | DTB 4.1.1.1 | negative guards surprising | R (the document says so itself) | | n/a |
| NRULE-51 | DTB 4.4.1 | casting by value loses source type | W | none | n/a |
| NRULE-52 | DTB 4.10.2.1 | `*` not a valid BCP-47 tag | W | none | n/a |
| NRULE-53 | DTB 4.11.4.4 | sublist formal mapping vs prose and examples | N | none found | NT |
| NRULE-54 | DTB 4.11.4 | union/intersect informal | W | none | n/a |
| NRULE-55 | DTB make-list | domain indices | W typo | none | n/a |
| NRULE-56 | DTB 4.8.1.13/14 | missing "unspecified" sentence | W | none | n/a |
| NRULE-57 | DTB 4 | outside-domain values unspecified | A (rif.md, ill-typed builtins) | | n/a |
| NRULE-58 | DTB 2.1 | lexical forms distinct constants | A (RIF-1 in rif.md) | | n/a |
| NRULE-59 | DTB 6 | schema defined for positional/named terms only, examples use frames | W | none | n/a |
| NRULE-60 | DTB 4.8 | "seven components" wording | W | none | n/a |
| NRULE-61 | SWRL 3 table D(z) | S(z) applied to data values | W | none | n/a |
| NRULE-62 | SWRL 3 table builtIn | names r, f; S applied to data | W | none | n/a |
| NRULE-63 | SWRL 3 | annotations "different" sentence | W typo | none | n/a |
| NRULE-64 | SWRL 3 | atoms satisfied by bindings | W | none | n/a |
| NRULE-65 | SWRL 3 | variables and individuals share URIs | W | none | n/a |
| NRULE-66 | SWRL 3, 8 | `op:numeric-add` vs `swrlb:add` | W | none | DIVERGENT-CONSTRUCTED (unknown built-in: ignored vs error) |
| NRULE-67 | SWRL 2.1, Ex. 5.1-5 | head built-in with head-only variable violates safety | W (example) | none | DIVERGENT-CONSTRUCTED |
| NRULE-68 | SWRL Ex. 4.1-3 vs 5.1-3 | creator argument order | W (example) | none | n/a |
| NRULE-69 | SWRL Ex. 4.1-4 | stray Style atom | W (example) | none | n/a |
| NRULE-70 | SWRL Ex. 6.1-3 vs 5.1-4 | head applied to airport vs loc; `owl:Item` | W (example) | none | n/a |
| NRULE-71 | SWRL 8, Ex. 5.1-5/6 | `swrlb` vs `swrlb#`, `xsd#int` vs `xsd int` | W | none | DIVERGENT-CONSTRUCTED (same as 66) |
| NRULE-72 | SWRL xsd vs text | element names, minOccurs, parent lists | W | none | n/a |
| NRULE-73 | SWRL 5 | zero/one-argument same/different atoms | W | none | NT |
| NRULE-74 | SWRL owl/rdf files | domain/range, `ruleml` entity bound to swrl namespace | W | none | FOLLOWS-TEXT (OWL API) |
| NRULE-75 | SWRL 8.2 | round/add/mod wording | W | none | n/a |
| NRULE-76 | SWRL 8.5 | duration built-in wording slips | W typo | none | n/a |
| NRULE-77 | SWRL 8.1 | `equal` on 1 vs 1.0, notEqual | W | none | UNIFORM-REPAIR |
| NRULE-78 | SWRL 8.7 | list built-ins underspecified | W | none | NT |
| NRULE-79 | SWRL 1, 2.1 | set vs sequence of atoms | W | none | n/a |
| NRULE-80 | SWRL 3 | datatype map for entailment | W | none | n/a |

Not individually re-checked in the text (judged from the translator's quote and plausibility, stated as W without deeper review): NRULE-3, 6, 7, 12, 16 to 19, 21, 22, 24, 26, 27, 30 to 35, 38, 40, 43 to 49, 51, 52, 54 to 56, 60, 61 to 65, 72, 75, 76, 78 to 80.

## Details

### NRULE-1: BLD base terms omit lists
- Source observation: coverage/rif-bld-core.md, observation 1.
- Spec text: "we will use the phrase base term to refer to simple, positional, or named-argument terms, or to terms of the form External(t)" ... "t(t[1] ... t[n]) is a positional term" if "t[1], ..., t[n] are base terms"; "t = s is an equality term, if t and s are base terms" (RIF-BLD 2.2, https://www.w3.org/TR/rif-bld/#Terms). Example in the same section: "List(Head | Tail) = List("a"^^xs:string ?Y "c"^^xs:string)".
- Review: the EBNF (2.6) is informative and allows List as TERM; but the normative XML schema (BLD appendix, group TERM includes List) also allows it, and the normative DTB function schemas take lists as arguments. So two normative texts disagree with the English definition. Intended reading is obvious, so low impact, but the contradiction is between normative parts.
- Lean: `Reading.listsAreBase` flag; the literal reading is faithfully modelled.
- Prior knowledge: first-edition errata page (https://www.w3.org/2005/rules/wiki/Errata_First_Edition) and the second-edition page (http://www.w3.org/2001/sw/wiki/RIF_Errata) do not mention it.
- Minimal input: `bld/doc_list_arg.rif`, `bld/doc_list_equality.rif`, `bld/validate.py` (schema copied from the spec appendix).
- Implementations: lxml 6.2.1 XML Schema validation of BLDRule.xsd: list as argument VALID, list equality VALID (`bld/validate.out.txt`). No RIF consumer was run.
- Field evidence: W3C approved tests use lists as arguments, e.g. Builtins_List (`func:sublist(List(0 1 2 3 4) 0 5)`), OpenLists, ListConstantEquality (https://www.w3.org/2005/rules/wiki/Test_Cases).
- Impact class: NOT-TESTED for consumers. Whoever implements the English definition literally would reject the standard built-in tests.

### NRULE-14: PRD matching lets the substitution bind a quantified variable (O2)
- Source observation: coverage/rif-prd.md, O2.
- Spec text: "σ matches ψ to Φ" requires "Var(ψ) ⊆ Dom(σ)", and for Exists "there is a substitution σ' that extends σ in such a way that σ' agrees with σ where σ is defined"; satisfaction: "there is a ground substitution σ that matches ψ" (PRD 2.2.1, 2.2.2, https://www.w3.org/TR/rif-prd/#Matching-substitution). Sec. 2.2: "The two specifications are equivalent and normative."
- Review: Var is defined as free variables (PRD 2.1). The inclusion (not equality) lets Dom(σ) contain ?x. Take σ = {c/?x} with p(c) not in Φ: σ' must agree, so Exists ?x p(?x) is not matched, so Not(Exists ?x p(?x)) is matched although p(john) is in Φ. Appendix 12 gives false. A careful reader would restrict σ to free variables, but the text does not say so, and the equivalence claim is false as written. Verdict N, with the caveat that the intended reading is clear.
- Lean: `not_exists_satisfied`, `not_exists_model`: faithful to the literal reading.
- Prior knowledge: not in first-edition errata (searched the saved errata page for Exists/Not).
- Implementations: no RIF-PRD consumer exists. Analogue (not RIF): CLIPS (clipspy 1.0.6) rule `(not (p (x ?x)))` over {p(john)} fires 0 times; Drools 7.74.1 `not P()` fires 0 times (`out/prd_engines.out.txt`). Production engines give the Appendix 12 answer.
- Impact class: NOT-TESTED for RIF consumers; affects only a reader implementing 2.2.1 literally.

### NRULE-15: Or-rule vs split rules (O3)
- Spec text: "A rule, R, whose condition ... consists of more than one disjunct, is equivalent, logically as well as operationally, to a set (or conjunction) of rules ..." (PRD 4.2.2).
- Review: the same section says the operational semantics "is specified ... for rules ... that have been normalized", so the normalisation is the definition for Or-rules, not a claim to be tested against an un-normalised instance semantics. With both disjuncts true an un-normalised instance fires once, normalised twice, but the text makes the second one authoritative. Verdict W (ambiguity with a clear intended reading); downgraded from the translator's rating.
- Lean: `normalisation_not_equivalent` compares the un-normalised 4.2.3 semantics with the normalised one: true, but not the intended reading.
- Minimal input: `prd_or_clips.py`, `prd_or_experta.py`, `java/DroolsOr.java`; p(a) and q(a) both present.
- Implementations: CLIPS (clipspy 1.0.6): rule with `(or ...)` 2 activations, split rules 2. experta 1.9.4: 2 and 2. Drools 7.74.1: 2 and 2 (`out/prd_engines.out.txt`).
- Impact class: FOLLOWS-TEXT: all three engines treat an Or rule as one rule per disjunct, so side effects double exactly as the normalisation says.

### NRULE-28: FLD aggregates lose multiplicity (obs. 3)
- Spec text: "S = {(IV*(?X),IV*(?X1), ..., IV*(?Xn)) | ...}" ... "let Sset denote the set of all elements x such that (x,x1,...,xn) ∈ S and Sbag denote the bag of all such elements x (i.e., Sbag can have repeated occurrences of the same element)" (FLD 3.4, https://www.w3.org/TR/rif-fld/).
- Review: S is a set of tuples and the grouping variables are fixed by I, so the x are distinct: Sbag has no repeats and equals Sset. Then `avg`, `count`, `sum` are over distinct values. The spec's own example `avg{?Sal [?Dept] | Exists ?Empl ...}` shows the intent of a bag of salaries; two employees with the same salary count once. Real defect in normative text; only FLD (no dialect uses aggregates; BLD has none).
- Lean: `aggrS_first_determines`.
- Prior knowledge: none found in the errata pages.
- Implementations: NOT-TESTED (no FLD implementation).
- Impact class: NOT-TESTED.

### NRULE-29: FLD remote terms ignore outer quantifiers (obs. 4)
- Spec text: "IÎ(φ) to be JÎ(ψ)" (FLD 3.7, Definition for remote term references), with J the structure adorned with I(r). Example 4 uses `?Stud[u:takes(?Semester)->?Crs]@ _univ(?U)` under `Forall ?Stud ?Crs ?Semester ?U`.
- Review: the variable assignment IV is a component of each structure, so ψ is evaluated with J's own IV, not the one of I that the Forall varies. The rule in Example 4 then does not connect ?Stud to the remote answer. The text's explanation ("J(r) determines the structure in which ψ is to be evaluated") does not mention transferring IV. Normative definition broken, repair easy.
- Lean: `remote_ignores_outer_vars`.
- Prior knowledge: none found.
- Implementations: NOT-TESTED (no consumer supports remote terms).
- Impact class: NOT-TESTED.

### NRULE-41: DTB rdf:PlainLiteral identifier
- Spec text: "rdf:PlainLiteral (http://www.w3.org/1999/02/22-rdf-syntax-ns#text), short name: text." (DTB 2.1, https://www.w3.org/TR/rif-dtb/#Constants_and_Symbol_Spaces). The datatype in RDF-PLAINLITERAL (REC 2012) has IRI `...#PlainLiteral`.
- Review: `#text` is the pre-2009 name (WG resolution "Publish rdf:text ..."). Inside DTB, `rdf:PlainLiteral` as CURIE with `rdf` = `...22-rdf-syntax-ns#` expands to `#PlainLiteral`, so the document contradicts itself. The symbol-space identifier is normative.
- Prior knowledge: not in the RIF errata pages.
- Field evidence: WG test Builtins_PlainLiteral uses `<Const type="&rdf;PlainLiteral">` (http://www.w3.org/2005/rules/test/repository/tc/Builtins_PlainLiteral/Builtins_PlainLiteral-premise.rif); riftr source `rif_in_rdf.py` line 242 matches `...ns#PlainLiteral` (read, not run; earlier audit tree `rif/wild/src/riftr`).
- Implementations: none run.
- Impact class: UNIFORM-REPAIR on the evidence read (tests and one converter use `#PlainLiteral`); not executed.

### NRULE-53: func:sublist mapping vs examples
- Spec text: "Returns a list ... continuing up to, but not including, the '?stop' position"; formal: "Ilist(ti ... tj) if ... i and j correspond to positions between 0 and n ... In case i is omitted it defaults to n"; examples `sublist(List(0 1 2 3 4) 0 5) = List(0 1 2 3 4)`, `... 2 4) = List(2 3)`, `... 0 0) = List()` (DTB 4.11.4.4).
- Review: three-way disagreement. Formula includes tj; examples exclude it. The default is given for i (start) as n but the prose says stop defaults to length. Stop 5 or 10 is outside "0 and n" yet shown. 0 0 is not "start before stop" yet gives `List()`. A reading by the formula gives different lists than the examples. Examples are informative, the mapping and prose are normative, and they disagree with each other.
- Lean: followed the examples and prose.
- Prior knowledge: none found. Field evidence: the only WG test using it (Builtins_List, `... 0 5`) agrees with the examples.
- Implementations: NOT-TESTED (no DTB implementation available; SWRLAPI's `swrlb:sublist` is a different SWRL built-in).
- Impact class: NOT-TESTED.

### NRULE-66 / 71: unknown or mis-spelled built-in IRIs (SWRL)
- Spec text: "identified using the http://www.w3.org/2003/11/swrlb namespace" (SWRL 8); examples use `&swrlb;#multiply`; Section 3: "builtIn(op:numeric-add ?x 5) is simply unsatisfiable".
- Review: editorial, but the effect on tools is observable. Rule body with a built-in IRI not in the swrlb# namespace (`xpath-operators#numeric-add`, `swrlb##add`, `swrlbadd`).
- Minimal input: `swrl/op_numeric_add.ofn`, `double_hash.ofn`, `no_hash.ofn`.
- Implementations: Openllet 2.6.5 ignores the rule with a warning "No builtin for ..."; SWRLAPI 2.1.4 raises "could not find built-in library for prefix"; HermiT 1.4.5.456 rejects any built-in atom ("built-in atoms are not supported yet"). Three different outcomes.
- Impact class: DIVERGENT-CONSTRUCTED (the divergence is about tools handling unknown built-ins, not a spec reading).

### NRULE-67: Example 5.1-5 violates the safety condition
- Spec text: "only variables that occur in the antecedent of a rule may occur in the consequent" (SWRL 2.1); Example 5.1-5 puts `multiply(inches feet 12)` in the head, `inches` occurs only there.
- Review: confirmed in the text. The example is informative; section 3 semantics nevertheless gives unsafe rules a meaning (universal over bindings).
- Minimal input: `swrl/ex515_head_builtin.ofn` (as printed), `ex515_body_builtin.ofn` (repaired), `swrl/unsafe_head_var.ofn` (`A(?x) -> B(?y)`, A(i), A(j)).
- Implementations:

| Tool | version | ex515 as printed | repaired (built-in in body) | `A(?x) -> B(?y)` |
|---|---|---|---|---|
| HermiT | 1.4.5.456 | error, built-ins unsupported | same error | i and j both typed B (universal over named individuals) |
| Openllet | 2.6.5 | rule ignored, warning "Head atom ... contains variables not found in body" | lengthInInches 36 | rule ignored, i, j only A |
| SWRLAPI + Drools | 2.1.4 / 7.74.1 | error "internal error generating Drools rule" | lengthInInches 36 | same error |

- Field evidence: none searched beyond this.
- Impact class: DIVERGENT-CONSTRUCTED. Anyone copying Example 5.1-5 gets no inference or an error.

### NRULE-74: namespace of the RDF rule vocabulary
- Review: the published example files bind the entity `ruleml` to the swrl namespace, so `ruleml:Imp` means `swrl#Imp`; Section 5 and the namespace list give RuleML a different namespace.
- Implementations: OWL API 4.5.29 and 5.5.1 read example6.1-1.owl as one `DLSafeRule`; when `ruleml` is bound to `http://www.w3.org/2003/11/ruleml` (`swrl/example6.1-1.ruleml-ns.owl`) no rule is produced and the rule becomes a plain class assertion on 14 other axioms (`out/swrl_tools.out.txt`). Examples 6.1-1 to 6.1-3 all load.
- Impact class: FOLLOWS-TEXT (files); a document using the other namespace loses its rules silently.

### NRULE-77: swrlb:equal on 1 and 1.0
- Review: text says "are the same"; tools decide by value.
- Implementations: Openllet 2.6.5 and SWRLAPI 2.1.4: `equal(1, 1.0)` true, `notEqual` false, `lessThanOrEqual` true; HermiT no built-ins. owlready2 0.51 Pellet could not run (bundled jar needs Java 25).
- Impact class: UNIFORM-REPAIR (two implementations agree on a value reading).

### Other normative items not run
NRULE-36, 37, 73, 78: no implementation of RIF-RDF/OWL combinations, SWRL single-argument same/different atoms, or SWRL list built-ins on RDF/OWL lists (Openllet has no list built-ins; SWRLAPI has `swrlb:sublist` and others working on its own collections, not tested).

## Tools and versions

Java 21.0.11; Python 3.12.12; clipspy 1.0.6 (CLIPS), experta 1.9.4, Drools/KIE 7.74.1 (mvel2 swapped to 2.5.2.Final for JDK 21), OWL API 4.5.29 with HermiT 1.4.5.456 (from robot.jar), OWL API 5.5.1 with Openllet 2.6.5, SWRLAPI 2.1.4, owlready2 0.51 (Pellet part unusable), lxml 6.2.1, Maven 3.9.9. Installed under `$DATA/newdefects/rules/`. Inputs, scripts and raw outputs: `semweb_ext/newdefects/rules/` (see RUN.txt).

## Not done

- No RIF consumer was run (none installable: FuXi and riftr need Python 2 or old rdflib/Prolog, RIF4J needs the missing IRIS jar, commercial products unavailable; PyPI has no RIF engine). Statements about RIF behaviour rest on spec text, the WG tests, and source reading.
- Web and mailing-list search was limited to the saved errata pages and the earlier audit; no new web search, so "none found" means not in those.
- NRULE entries marked "not individually re-checked" were judged from the quote only.
- PRD O1, O4 to O13, FLD 1, 2, 5 to 10 and similar were not read against the Lean statements.
