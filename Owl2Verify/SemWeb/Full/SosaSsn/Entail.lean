import Owl2Verify.SemWeb.Full.SosaSsn.Checks

/-!
# SOSA / SSN full translation, part 8: role restrictions, description-logic labels, entailments
-/

namespace Owl2Verify.SemWeb.Full.SosaSsn

set_option maxRecDepth 200000

/-! ## OWL 2 DL role restrictions -/

/-- SOSA, SSN, the System Capabilities module and the Sample Relations module satisfy the simple-role
and regular-hierarchy restrictions of OWL 2 Section 11.2, alone. -/
theorem core_modules_role_restrictions :
    roleRestrictionsOk (Lib.axiomsOf fileLib sosaIri) = true ∧
    roleRestrictionsOk (Lib.axiomsOf fileLib ssnIri) = true ∧
    roleRestrictionsOk (Lib.axiomsOf fileLib ssnSystemIri) = true ∧
    roleRestrictionsOk (Lib.axiomsOf fileLib samplingIri) = true := by decide +kernel

/-- SSN together with the OBOE alignment: `sosa:hasFeatureOfInterest` is the right-hand side of the
chain of Section 6.4.3 (hence non-simple), and SSN restricts it by `EXACTLY 1` (Observation,
Actuation, Sampling): not OWL 2 DL. -/
theorem ssn_with_oboe_not_dl :
    simpleViolations (ssnOnto.axioms ++ sosaOnto.axioms ++ oboeRows) = [rn (sosa "hasFeatureOfInterest")] := by
  decide +kernel

/-- SOSA with the OBOE alignment alone is fine (SOSA has no cardinality restrictions). -/
theorem sosa_with_oboe_dl : roleRestrictionsOk (sosaOnto.axioms ++ oboeRows) = true := by decide +kernel

/-- SSN with the SSNX alignment as the text prints it: the chain
`oldssn:hasMeasurementCapability ∘ oldssn:forProperty ⊑ oldssn:observes`, together with
`oldssn:observes ≡ sosa:observes ⊑ ssn:forProperty ≡ oldssn:forProperty`, has no admissible order
(`forProperty < observes` but `observes →* forProperty`): the property hierarchy is not regular. -/
theorem ssnx_text_irregular :
    regularHierarchy (sosaOnto.axioms ++ ssnOnto.axioms ++ ssnSystemOnto.axioms ++ ssnxRows) = false := by
  decide +kernel

/-- The served SSNX file lacks that chain and is regular. -/
theorem ssnx_file_regular :
    regularHierarchy (sosaOnto.axioms ++ ssnOnto.axioms ++ ssnSystemOnto.axioms ++ ssnxRowsFile) = true := by
  decide +kernel

/-- Without that chain the text and the file differ by exactly that one axiom. -/
theorem ssnx_file_is_text_minus_chain1 : ssnxRows.length = ssnxRowsFile.length + 1 := by decide +kernel

/-- In the rows of 6.2 as printed (`ssnxRowsFile` is the printed rows minus one chain),
`oldssn:sensingMethodUsed ≡ sosa:usedProcedure` is non-simple (`sosa:usedProcedure` is the
right-hand side of chains of SSN) yet the printed row for `oldssn:Observation` restricts it by
`qualifiedCardinality 1`: non-simple role in a number restriction (by the text of Section 11.2, in
which `EquivalentObjectProperties` gives `→` in both directions).  Correction after review
(NVOCB-3): this describes the document's table only; the served SSNX file has `allValuesFrom` on
`sensingMethodUsed` and no number restriction on it, and is free of such violations
(`served_ssnx_simple`, `FileChecks`). -/
theorem ssnx_nonsimple_cardinality :
    simpleViolations (sosaOnto.axioms ++ ssnOnto.axioms ++ ssnSystemOnto.axioms ++ ssnxRowsFile) =
      [rn (old "sensingMethodUsed")] := by decide +kernel

/-! ## Description-logic labels (Section 3) -/

/-- "the new lightweight SOSA ontology is ALI(D)": the constructors used by SOSA are inverse
properties and datatypes only. -/
theorem sosa_is_ALID : featuresUsed sosaOnto.axioms = [Feat.inv, Feat.data] ∧
    featuresWithin sosaOnto.axioms allowedALID = true := by decide +kernel

/-- "the new SSN is ALRIN(D)": SSN together with SOSA stays within inverse, number restrictions,
property chains / hierarchy and datatypes; it does use constructors beyond ALI(D). -/
theorem ssn_is_ALRIND :
    featuresWithin (sosaOnto.axioms ++ ssnOnto.axioms) allowedALRIND = true ∧
    featuresWithin (sosaOnto.axioms ++ ssnOnto.axioms) allowedALID = false := by decide +kernel

/-- The System Capabilities module stays within the SSN label. -/
theorem system_within_ALRIND :
    featuresWithin (sosaOnto.axioms ++ ssnOnto.axioms ++ ssnSystemOnto.axioms) allowedALRIND = true := by decide +kernel

/-! ## Entailments of the axioms -/

/-- The axioms of SOSA and SSN: the import closure of SSN is `{ssn, sosa}`
(`ssn_closure_file`). -/
def ssnAxs : List Ax := ssnOnto.axioms ++ sosaOnto.axioms

/-- The axioms of SOSA, SSN and the System Capabilities module (its import closure). -/
def sysAxs : List Ax := ssnSystemOnto.axioms ++ ssnOnto.axioms ++ sosaOnto.axioms

/-- The inverse property axioms are entailed in both directions. -/
theorem hasSample_isSampleOf_inverse :
    Entails ssnAxs (.inverseOf (sosa "isSampleOf") (sosa "hasSample")) :=
  entails_inverseOf_symm (entails_of_mem (by decide +kernel))

/-- 4.5.2.2 / 4.5.2.3: `sosa:hasSample` is inverse functional and `sosa:isSampleOf` functional; each
follows from the other through `owl:inverseOf`. -/
theorem isSampleOf_functional_entails_hasSample_invFunctional :
    Entails ssnAxs (.invFunctional (rn (sosa "hasSample"))) := by
  intro I hI x y z hy hz
  have hf : (Ax.functional (rn (sosa "isSampleOf"))).sat I := hI _ (by decide +kernel)
  have hinv : (Ax.inverseOf (sosa "hasSample") (sosa "isSampleOf")).sat I := hI _ (by decide +kernel)
  simp only [Ax.sat, Interp.rl] at hf hy hz hinv ⊢
  exact hf x y z ((hinv y x).1 hy) ((hinv z x).1 hz)

/-- Consequence of 4.9.2.7/8 and 4.3.2.1: if an Observation was made by a Sensor that implements a
Procedure, then the Observation used that Procedure (chain axiom of `sosa:usedProcedure`), and the
value is a Procedure (`ONLY sosa:Procedure` on `usedProcedure`). -/
theorem observation_used_procedure :
    ∀ I : Interp, I.Models ssnAxs → ∀ o s p : I.Δ, I.cls (sosa "Observation") o →
      I.rel (sosa "madeBySensor") o s → I.rel (ssn "implements") s p →
      I.rel (sosa "usedProcedure") o p ∧ I.cls (sosa "Procedure") p := by
  intro I hI o s p ho hs hp
  have hc : (Ax.chain [rn (sosa "madeBySensor"), rn (ssn "implements")] (rn (sosa "usedProcedure"))).sat I :=
    hI _ (by decide +kernel)
  have hr : (Ax.subClass (ca (sosa "Observation"))
      (.allV (rn (sosa "usedProcedure")) (ca (sosa "Procedure")))).sat I := hI _ (by decide +kernel)
  have hu : I.rel (sosa "usedProcedure") o p := by
    have := hc o p ⟨s, hs, p, hp, rfl⟩
    exact this
  exact ⟨hu, hr o ho p hu⟩

/-- A consequence of the System Capabilities axioms that the document does not state: every System
that has an operating range is a FeatureOfInterest (`hasOperatingRange` is a subproperty of
`ssn:hasProperty`, whose inverse `ssn:isPropertyOf` is restricted to `sosa:FeatureOfInterest` on
every `ssn:Property`).  This is an entailment, not a defect: review (NVOCB-10) found it intended
(the working group states that the feature of interest of a system capability is the system
itself, w3c/sdw-sosa-ssn issue 571). -/
theorem system_with_range_is_FOI :
    Entails sysAxs (.subClass (.inter (ca (ssn "System")) (.someV (rn (ssnS "hasOperatingRange")) .top))
      (ca (sosa "FeatureOfInterest"))) := by
  intro I hI x hx
  obtain ⟨hsys, y, hxy, -⟩ := hx
  have h1 : (Ax.subClass (ca (ssn "System"))
      (.allV (rn (ssnS "hasOperatingRange")) (ca (ssnS "OperatingRange")))).sat I := hI _ (by decide +kernel)
  have h2 : (Ax.subClass (ca (ssnS "OperatingRange")) (ca (ssn "Property"))).sat I := hI _ (by decide +kernel)
  have h3 : (Ax.subRole (rn (ssnS "hasOperatingRange")) (rn (ssn "hasProperty"))).sat I := hI _ (by decide +kernel)
  have h4 : (Ax.inverseOf (ssn "hasProperty") (ssn "isPropertyOf")).sat I := hI _ (by decide +kernel)
  have h5 : (Ax.subClass (ca (ssn "Property"))
      (.allV (rn (ssn "isPropertyOf")) (ca (sosa "FeatureOfInterest")))).sat I := hI _ (by decide +kernel)
  simp only [Ax.sat, CE.ev, Interp.rl] at h1 h2 h3 h4 h5 hsys hxy ⊢
  exact h5 y (h2 y (h1 x hsys y hxy)) x ((h4 x y).1 (h3 x y hxy))

end Owl2Verify.SemWeb.Full.SosaSsn
