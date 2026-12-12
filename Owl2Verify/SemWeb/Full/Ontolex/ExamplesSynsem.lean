import Owl2Verify.SemWeb.Full.Ontolex.Modules

/-!
  Owl2Verify.SemWeb.Full.Ontolex.ExamplesSynsem
  The worked examples of Sections 4 (synsem) and 5 (decomp), transcribed by hand, with the
  readings of ontology mappings (4.2-4.3) and phrase-structure yields (5.3).
-/

namespace Owl2Verify.SemWeb.Full.Ontolex.ExamplesSynsem

open Owl2Verify.SemWeb.Full.Ontolex
open Term

private abbrev T (x : Term) : Node := Node.t x

/-! ### External LexInfo declarations required by 4.1 -/

-- lexinfo:subject 108, lexinfo:directObject 109, lexinfo:prepositionalArg 119,
-- lexinfo:indirectObject 171, lexinfo:prepositionalAdjunct 143,
-- lexinfo:copulativeSubject 189, lexinfo:attributiveArg 191
/-- 4.1: "the external property used needs to be a sub-property of synArg": the LexInfo
    argument properties used by the examples, declared as such (external ontology). -/
def lexinfoDecls : List Ax :=
  [.subProp (.n 108) (T synArg), .subProp (.n 109) (T synArg), .subProp (.n 119) (T synArg),
   .subProp (.n 171) (T synArg), .subProp (.n 143) (T synArg), .subProp (.n 189) (T synArg),
   .subProp (.n 191) (T synArg)]

/-- The argument properties: synArg and its declared sub-properties. -/
def argProps : List Node := [T synArg, .n 108, .n 109, .n 119, .n 171, .n 143, .n 189, .n 191]

/-- The ontology together with the LexInfo declarations. -/
def O : List Ax := ontology ++ lexinfoDecls

abbrev R : List Rule := rulesOf O

theorem R_sub : ∀ r ∈ R, r ∈ rulesOf O := fun _ h => h

/-! ### 4.1-4.2 own -/

-- :own_lex 100, :own_form 101, :own_frame_transitive 102, :own_subj 103, :own_obj 104,
-- :own_ontomap 105, dbo:owner 106, lexinfo:TransitiveFrame 107
/-- 4.2 "own" (third listing, which subsumes the first two). -/
def exOwn : Graph :=
  [ty (.n 100) (T LexicalEntry), tr (.n 100) (T canonicalForm) (.n 101),
   tr (.n 100) (T synBehavior) (.n 102), tr (.n 100) (T denotes) (.n 106),
   tr (.n 101) (T writtenRep) (.lang "own" "en"),
   ty (.n 102) (.n 107), tr (.n 102) (.n 108) (.n 103), tr (.n 102) (.n 109) (.n 104),
   ty (.n 105) (T OntoMap), tr (.n 105) (T subjOfProp) (.n 104),
   tr (.n 105) (T objOfProp) (.n 103)]

/-- The frame is entailed to be a SyntacticFrame (range of synBehavior) and, through the
    LexInfo declarations, its arguments are synArg values and SyntacticArguments. -/
theorem exOwn_entailed :
    Entails O exOwn (ty (.n 102) (T SyntacticFrame)) ∧
    Entails O exOwn (tr (.n 102) (T synArg) (.n 103)) ∧
    Entails O exOwn (ty (.n 104) (T SyntacticArgument)) :=
  ⟨entails_of_mem_closure R_sub 1 (by decide +kernel),
   entails_of_mem_closure R_sub 1 (by decide +kernel),
   entails_of_mem_closure R_sub 2 (by decide +kernel)⟩

/-- 4.1 sub-property requirement: with the declarations, the frame's argument properties are
    all synArg or declared sub-properties; with synArg alone they are not. -/
theorem exOwn_argProps :
    frameArgPropsOk argProps (closure R 2 exOwn) = true ∧
    frameArgPropsOk [T synArg] (closure R 2 exOwn) = false := by decide +kernel

/-- The listing's OntoMap carries no reference and is not linked to a sense: its reading is
    empty (see Observations). -/
theorem exOwn_reading_empty :
    reading argProps (closure R 2 exOwn) [.n 102] (.n 102) (.n 105) [] = ⟨[], []⟩ := by
  decide +kernel

/-! ### 4.2 father (of) -/

-- :father_of 110, :father_form 111, :father_of_nounpp 112, lexinfo:NounPPFrame 113,
-- :arg1 114, :arg2 115, :father_sense_ontomap 116, dbo:father 117, :of 118,
-- lexinfo:partOfSpeech 121, lexinfo:noun 120
/-- 4.2 "father (of)". -/
def exFather : Graph :=
  [ty (.n 110) (T LexicalEntry), tr (.n 110) (.n 121) (.n 120),
   tr (.n 110) (T canonicalForm) (.n 111), tr (.n 110) (T synBehavior) (.n 112),
   tr (.n 110) (T sense) (.n 116),
   ty (.n 111) (T Form), tr (.n 111) (T writtenRep) (.lang "father" "en"),
   ty (.n 112) (.n 113), tr (.n 112) (.n 108) (.n 114), tr (.n 112) (.n 119) (.n 115),
   ty (.n 116) (T OntoMap), ty (.n 116) (T LexicalSense), tr (.n 116) (T ontoMapping) (.n 116),
   tr (.n 116) (T reference) (.n 117), tr (.n 116) (T subjOfProp) (.n 115),
   tr (.n 116) (T objOfProp) (.n 114),
   tr (.n 115) (T marker) (.n 118)]

/-- "the subject in a copula construct such as "X is father of Y" (:arg1 below) corresponds to
    the 2nd argument of the property father, and the prepositional argument at position Y
    (:arg2 below) corresponds to the 1st argument": reading father(arg2, arg1). -/
theorem exFather_reading :
    reading argProps (closure R 2 exFather) [.n 112] (.n 112) (.n 116) [] =
      ⟨[], [.binary (.n 117) (.n 115) (.n 114)]⟩ := by decide +kernel

/-- The example conforms to every axiom (closed world, after closure); the OntoMap and the
    sense share one URI, as recommended in 4.2. -/
theorem exFather_no_violations : violations O (closure R 2 exFather) = [] := by decide +kernel

/-- 4.2 recommendation: "it is recommended that in the case that a lexicon requires both the
    ontology map and the lexical sense, then these two entities are defined using the same
    URI". -/
def sameUriRecommendation (g : Graph) : Bool := g.all fun t => t.p != T ontoMapping || t.s == t.o

theorem exFather_same_uri : sameUriRecommendation exFather = true := by decide +kernel

/-! ### 4.2 operate (in) -/

-- :operate_in 122, :operate_form 123, :operate_intransitivepp 124, :operate_subj 125,
-- :operate_pobj 126, :operate_sense_ontomap 127, dbo:regionServed 128, :in 129,
-- lexinfo:verb 140
/-- 4.2 "operate (in)". -/
def exOperate : Graph :=
  [ty (.n 122) (T LexicalEntry), tr (.n 122) (.n 121) (.n 140),
   tr (.n 122) (T canonicalForm) (.n 123), tr (.n 122) (T synBehavior) (.n 124),
   tr (.n 122) (T sense) (.n 127),
   ty (.n 123) (T Form), tr (.n 123) (T writtenRep) (.lang "operate" "en"),
   ty (.n 124) (T SyntacticFrame), tr (.n 124) (.n 108) (.n 125), tr (.n 124) (.n 119) (.n 126),
   ty (.n 127) (T LexicalSense), ty (.n 127) (T OntoMap),
   tr (.n 127) (T ontoMapping) (.n 127), tr (.n 127) (T reference) (.n 128),
   tr (.n 127) (T subjOfProp) (.n 125), tr (.n 127) (T objOfProp) (.n 126),
   tr (.n 126) (T marker) (.n 129)]

/-- "in a construction such as `X operates in Y', the X refers to the subject of the property
    regionServed, and the Y refers to the object": regionServed(subj, pobj). -/
theorem exOperate_reading :
    reading argProps (closure R 2 exOperate) [.n 124] (.n 124) (.n 127) [] =
      ⟨[], [.binary (.n 128) (.n 125) (.n 126)]⟩ := by decide +kernel

theorem exOperate_no_violations : violations O (closure R 2 exOperate) = [] := by decide +kernel

/-! ### 4.3 launch: submaps and optional arguments -/

-- :launch 130, :launch_canonical_form 131, :launch_transitive_pp 132, :arg1 133, :arg2 134,
-- :arg3 135, :in 136, :launch_sense_ontomap 137, :launch_submap1 138, :launch_submap2 139,
-- dbo:product 141, dbo:launchDate 144, lexinfo:TransitivePPFrame 142
/-- 4.3 "launch". -/
def exLaunch : Graph :=
  [ty (.n 130) (T LexicalEntry), tr (.n 130) (.n 121) (.n 140),
   tr (.n 130) (T canonicalForm) (.n 131), tr (.n 130) (T synBehavior) (.n 132),
   tr (.n 130) (T sense) (.n 137),
   tr (.n 131) (T writtenRep) (.lang "launch" "en"),
   ty (.n 132) (.n 142), tr (.n 132) (.n 108) (.n 133), tr (.n 132) (.n 109) (.n 134),
   tr (.n 132) (.n 143) (.n 135),
   tr (.n 135) (T marker) (.n 136), tr (.n 135) (T optional) (.bool true),
   ty (.n 137) (T LexicalSense), ty (.n 137) (T OntoMap), tr (.n 137) (T ontoMapping) (.n 137),
   tr (.n 137) (T submap) (.n 138), tr (.n 137) (T submap) (.n 139),
   tr (.n 138) (T reference) (.n 141), tr (.n 138) (T subjOfProp) (.n 133),
   tr (.n 138) (T objOfProp) (.n 134),
   tr (.n 139) (T reference) (.n 144), tr (.n 139) (T subjOfProp) (.n 134),
   tr (.n 139) (T objOfProp) (.n 135)]

/-- "the meaning of the phrase X launched Y in Z is a composition of the properties
    dbpedia:product and dbpedia:launchDate": product(arg1,arg2) ∧ launchDate(arg2,arg3). -/
theorem exLaunch_reading :
    reading argProps (closure R 2 exLaunch) [.n 132] (.n 132) (.n 137) [] =
      ⟨[], [.binary (.n 141) (.n 133) (.n 134), .binary (.n 144) (.n 134) (.n 135)]⟩ := by
  decide +kernel

/-- "allowing to assign the correct semantics to an expression such as X launched Y by
    existentially quantifying over the year": with arg3 omitted, arg3 is existential; only
    the optional argument may be omitted. -/
theorem exLaunch_optional :
    reading argProps (closure R 2 exLaunch) [.n 132] (.n 132) (.n 137) [.n 135] =
      ⟨[.n 135], [.binary (.n 141) (.n 133) (.n 134), .binary (.n 144) (.n 134) (.n 135)]⟩ ∧
    omissionAllowed exLaunch [.n 135] = true ∧ omissionAllowed exLaunch [.n 133] = false := by
  decide +kernel

/-- The complex sense has no reference of its own, so the closed-world reading of
    "LexicalSense SubClassOf: reference exactly 1 rdfs:Resource" fails on it (and only that);
    under the open-world semantics it entails some unnamed reference (see Observations). -/
theorem exLaunch_violations :
    violations O (closure R 2 exLaunch) =
      [.subClass (T LexicalSense) (.exactQ 1 (T reference) .top)] := by decide +kernel

/-! ### 4.3 give: diathesis alternation -/

-- :give 150, :give_form 151, :give_ditransitive 152, :give_transitive_pp 153,
-- :give_subj1 154, :give_dobj1 155, :give_pobj1 156, :give_subj2 157, :give_iobj2 158,
-- :give_dobj2 159, :giving_sense_ontomap 160, SUMO Giving 161, submaps 162-164,
-- SUMO agent 165, patient 166, destination 167, :giving_event 168, :to 169,
-- lexinfo:DitransitiveFrame 170
/-- 4.3 "give" (X gave Y Z / X gave Z to Y). -/
def exGive : Graph :=
  [ty (.n 150) (T LexicalEntry), tr (.n 150) (.n 121) (.n 140),
   tr (.n 150) (T canonicalForm) (.n 151),
   tr (.n 150) (T synBehavior) (.n 152), tr (.n 150) (T synBehavior) (.n 153),
   tr (.n 150) (T sense) (.n 160),
   ty (.n 151) (T Form), tr (.n 151) (T writtenRep) (.lang "give" "en"),
   ty (.n 153) (.n 142), tr (.n 153) (.n 108) (.n 154), tr (.n 153) (.n 109) (.n 155),
   tr (.n 153) (.n 119) (.n 156),
   ty (.n 152) (.n 170), tr (.n 152) (.n 108) (.n 157), tr (.n 152) (.n 171) (.n 158),
   tr (.n 152) (.n 109) (.n 159),
   ty (.n 160) (T LexicalSense), ty (.n 160) (T OntoMap), tr (.n 160) (T ontoMapping) (.n 160),
   tr (.n 160) (T reference) (.n 161),
   tr (.n 160) (T submap) (.n 162), tr (.n 160) (T submap) (.n 163),
   tr (.n 160) (T submap) (.n 164),
   tr (.n 162) (T reference) (.n 165), tr (.n 162) (T subjOfProp) (.n 168),
   tr (.n 162) (T objOfProp) (.n 154), tr (.n 162) (T objOfProp) (.n 157),
   tr (.n 163) (T reference) (.n 166), tr (.n 163) (T subjOfProp) (.n 168),
   tr (.n 163) (T objOfProp) (.n 159), tr (.n 163) (T objOfProp) (.n 155),
   tr (.n 164) (T reference) (.n 167), tr (.n 164) (T subjOfProp) (.n 168),
   tr (.n 164) (T objOfProp) (.n 158), tr (.n 164) (T objOfProp) (.n 156),
   tr (.n 156) (T marker) (.n 169)]

/-- Reading of the ditransitive frame: ∃ e. Giving ∧ agent(e,subj2) ∧ patient(e,dobj2) ∧
    destination(e,iobj2). -/
theorem exGive_ditransitive :
    reading argProps (closure R 2 exGive) [.n 152, .n 153] (.n 152) (.n 160) [] =
      ⟨[.n 168], [.const (.n 161), .binary (.n 165) (.n 168) (.n 157),
        .binary (.n 166) (.n 168) (.n 159), .binary (.n 167) (.n 168) (.n 158)]⟩ := by
  decide +kernel

/-- Renaming of nodes in a reading. -/
def renameReading (f : Node → Node) (r : Reading) : Reading :=
  ⟨r.exists_.map f, r.atoms.map fun a => match a with
    | .unary p x => .unary p (f x) | .binary p x y => .binary p (f x) (f y) | .const p => .const p⟩

/-- The argument correspondence between the two frames (subject, direct object, and the
    indirect object / prepositional object). -/
def giveRename (x : Node) : Node :=
  if x = .n 157 then .n 154 else if x = .n 159 then .n 155 else if x = .n 158 then .n 156 else x

/-- "X gave Y Z and X gave Z to Y, which in our modelling represent the same ontological
    meaning": the two readings coincide up to the argument correspondence. -/
theorem exGive_same_meaning :
    renameReading giveRename
        (reading argProps (closure R 2 exGive) [.n 152, .n 153] (.n 152) (.n 160) []) =
      reading argProps (closure R 2 exGive) [.n 152, .n 153] (.n 153) (.n 160) [] := by
  decide +kernel

/-! ### 4.3 female: adjectives -/

-- :female 180, :female_canonical_form 181, :female_syn 182, :female_syn1 183,
-- :female_sense_ontomap 184, restriction blank b 10, dbo:gender 185, dbr:Female 186,
-- :female_arg 187, lexinfo:AdjectivePredicateFrame 188, lexinfo:AdjectiveAttributiveFrame 190,
-- lexinfo:adjective 192
/-- 4.3 "female". -/
def exFemale : Graph :=
  [ty (.n 180) (T LexicalEntry), tr (.n 180) (.n 121) (.n 192),
   tr (.n 180) (T canonicalForm) (.n 181), tr (.n 180) (T synBehavior) (.n 182),
   tr (.n 180) (T synBehavior) (.n 183), tr (.n 180) (T sense) (.n 184),
   tr (.n 181) (T writtenRep) (.lang "female" "en"),
   tr (.n 184) (T reference) (.b 10), ty (.b 10) (.e .owlRestriction),
   tr (.b 10) (.e .owlOnProperty) (.n 185), tr (.b 10) (.e .owlHasValue) (.n 186),
   tr (.n 184) (T ontoMapping) (.n 184), tr (.n 184) (T isA) (.n 187),
   ty (.n 182) (.n 188), tr (.n 182) (.n 189) (.n 187),
   ty (.n 183) (.n 190), tr (.n 183) (.n 191) (.n 187)]

/-- "The copulative subject in an expression such as "Mary is female" is bound to this single
    argument of the corresponding ontological predicate": the reading in both frames is the
    unary atom (∃gender.{female})(arg). -/
theorem exFemale_reading :
    reading argProps (closure R 2 exFemale) [.n 182, .n 183] (.n 182) (.n 184) [] =
      ⟨[], [.unary (.b 10) (.n 187)]⟩ ∧
    reading argProps (closure R 2 exFemale) [.n 182, .n 183] (.n 183) (.n 184) [] =
      ⟨[], [.unary (.b 10) (.n 187)]⟩ := by decide +kernel

/-- One argument shared by two frames: no axiom forbids it (synArg is not inverse
    functional), and the example conforms. -/
theorem exFemale_no_violations : violations O (closure R 2 exFemale) = [] := by decide +kernel

/-! ### 4.4 Conditions: ride -/

/-- 4.4 example: "synsem:semArg :subj, :obj" uses a property semArg that the document does
    not define (see Observations). -/
theorem semArg_undefined : (Term.all.map Term.name).contains "semArg" = false := by
  decide +kernel

/-! ### 5.1-5.3 Decomposition -/

-- :AfricanSwineFever 200, :SwineFever 201, :Lungenentzündung 202, :Lunge_lex 203,
-- :Entzündung_lex 204
/-- 5.1 subterm examples. -/
def exSubterm : Graph :=
  [ty (.n 200) (T LexicalEntry), tr (.n 200) (T subterm) (.n 201),
   ty (.n 202) (T LexicalEntry), tr (.n 202) (T subterm) (.n 203),
   tr (.n 202) (T subterm) (.n 204)]

theorem exSubterm_entries : Entails O exSubterm (ty (.n 204) (T LexicalEntry)) :=
  entails_of_mem_closure R_sub 1 (by decide +kernel)

-- :African_comp 205, :Swine_comp 206, :Fever_comp 207
/-- 5.2 first components example (constituents without order). -/
def exComponents : Graph :=
  [ty (.n 200) (T MultiwordExpression), tr (.n 200) (T constituent) (.n 205),
   tr (.n 200) (T constituent) (.n 206), tr (.n 200) (T constituent) (.n 207),
   tr (.n 200) (T subterm) (.n 201),
   ty (.n 205) (T Component), ty (.n 206) (T Component), ty (.n 207) (T Component),
   ty (.n 201) (T MultiwordExpression), tr (.n 201) (T constituent) (.n 206),
   tr (.n 201) (T constituent) (.n 207)]

/-- "Note that the property constituent alone is not sufficient to specify the order of
    components": no order is defined. -/
theorem exComponents_unordered : orderedConstituents exComponents (.n 200) = none := by
  decide +kernel

-- :comunidad_autonoma_lex 210, :comunidad_component 211, :autonoma_component 212,
-- :comunidad_lex 213, :autonomo_lex 214, lexinfo:gender 215, feminine 216, number 217,
-- singular 218, dbo:federalState 219, canonical form 220
/-- 5.2 comunidad autónoma, second listing (with rdf:_1, rdf:_2). -/
def exComunidad : Graph :=
  [ty (.n 210) (T LexicalEntry), tr (.n 210) (T constituent) (.n 211),
   tr (.n 210) (.e (.rdfN 1)) (.n 211), tr (.n 210) (T constituent) (.n 212),
   tr (.n 210) (.e (.rdfN 2)) (.n 212), tr (.n 210) (T denotes) (.n 219),
   tr (.n 210) (T canonicalForm) (.n 220),
   tr (.n 220) (T writtenRep) (.lang "comunidad autónoma" "es"),
   ty (.n 211) (T Component), tr (.n 211) (T correspondsTo) (.n 213),
   ty (.n 212) (T Component), tr (.n 212) (T correspondsTo) (.n 214),
   tr (.n 212) (.n 215) (.n 216), tr (.n 212) (.n 217) (.n 218)]

theorem exComunidad_order :
    orderedConstituents exComunidad (.n 210) = some [.n 211, .n 212] ∧
    phraseYield exComunidad 3 (.n 210) = some [.n 213, .n 214] := by decide +kernel

-- :AfricanSwineFever_root 230, :African_node 231, :SwineFever_node 232, :Swine_node 233,
-- :Fever_node 234, :African 235, :Swine 236, :Fever 237, olia:hasTag 238, penn:NP 239,
-- penn:JJ 240, penn:NN 241
/-- 5.3 phrase structure of African swine fever (the listing's "rdf:_1 Swine_node" lacks the
    colon; transcribed as :Swine_node). -/
def exPhrase : Graph :=
  [ty (.n 230) (T Component), tr (.n 230) (T correspondsTo) (.n 200),
   tr (.n 230) (T constituent) (.n 231), tr (.n 230) (T constituent) (.n 232),
   tr (.n 230) (.e (.rdfN 1)) (.n 231), tr (.n 230) (.e (.rdfN 2)) (.n 232),
   tr (.n 230) (.n 238) (.n 239),
   ty (.n 231) (T Component), tr (.n 231) (T correspondsTo) (.n 235), tr (.n 231) (.n 238) (.n 240),
   ty (.n 232) (T Component), tr (.n 232) (T constituent) (.n 233),
   tr (.n 232) (T constituent) (.n 234),
   tr (.n 232) (.e (.rdfN 1)) (.n 233), tr (.n 232) (.e (.rdfN 2)) (.n 234),
   tr (.n 232) (.n 238) (.n 239),
   ty (.n 233) (T Component), tr (.n 233) (T correspondsTo) (.n 236), tr (.n 233) (.n 238) (.n 241),
   ty (.n 234) (T Component), tr (.n 234) (T correspondsTo) (.n 237), tr (.n 234) (.n 238) (.n 241)]

/-- The tree yields African, Swine, Fever in this order. -/
theorem exPhrase_yield : phraseYield exPhrase 4 (.n 230) = some [.n 235, .n 236, .n 237] := by
  decide +kernel

-- :know 250, :know_frame 251, :subject 252, :directObject 253, :know_root 254, :X_node 255,
-- :knowY_node 256, :know_node 257, :Y_node 258, lexinfo:directObjet (sic) 259,
-- penn:S 260, penn:VP 261, penn:V 262
/-- 5.3 "know": a frame as the target of correspondsTo. -/
def exKnow : Graph :=
  [ty (.n 250) (T Word), tr (.n 250) (T synBehavior) (.n 251),
   ty (.n 251) (T SyntacticFrame), tr (.n 251) (.n 108) (.n 252), tr (.n 251) (.n 259) (.n 253),
   ty (.n 254) (T Component), tr (.n 254) (T correspondsTo) (.n 251),
   tr (.n 254) (T constituent) (.n 255), tr (.n 254) (T constituent) (.n 256),
   tr (.n 254) (.n 238) (.n 260),
   ty (.n 255) (T Component), tr (.n 255) (T correspondsTo) (.n 252), tr (.n 255) (.n 238) (.n 239),
   ty (.n 256) (T Component), tr (.n 256) (T constituent) (.n 257),
   tr (.n 256) (T constituent) (.n 258), tr (.n 256) (.n 238) (.n 261),
   ty (.n 257) (T Component), tr (.n 257) (T correspondsTo) (.n 250), tr (.n 257) (.n 238) (.n 262),
   ty (.n 258) (T Component), tr (.n 258) (T correspondsTo) (.n 253), tr (.n 258) (.n 238) (.n 239)]

/-- The know tree gives no order (no rdf:_n), so no yield. -/
theorem exKnow_no_order : phraseYield exKnow 4 (.n 254) = none := by decide +kernel

/-- "making the frame the target of the correspondsTo property" conflicts, under the
    closed-world reading, with "Range: LexicalEntry or SyntacticArgument" of correspondsTo;
    the range check fails on the closure. -/
theorem exKnow_range_conflict :
    cwCheck (closure R 2 exKnow)
      (.range (T correspondsTo) (.union (.named (T LexicalEntry))
        (.named (T SyntacticArgument)))) = false := by decide +kernel

end Owl2Verify.SemWeb.Full.Ontolex.ExamplesSynsem
