# Basic Formal Ontology (BFO) 2020: Lean translation coverage

## Documents

* BFO 2020, the ontology standardised as ISO/IEC 21838-2:2021. **The ISO text itself was not read**: it is not freely available, and no unofficial copy was used. The translation is of the officially published BFO 2020 artefacts in the BFO repository `https://github.com/BFO-ontology/BFO-2020`, commit `bd1fb61c5fa4e358fc9690f0d214b1ac63fae594` (6 October 2026, "Update to FOL axiomatization"; recorded in `src/COMMIT.txt`). The CLIF files carry the header "BFO 2020 Axiomatization, generated 2026/10/06"; this repository version postdates the ISO publication, and the README says `bfo-core.owl` differs from the `bfo-2020.owl` released with 21838-2 (renamed relations). Saved under `$DATA/semweb-audit-scratch/full/bfo/src/` with the same paths as in the repository:
  * `21838-2/common-logic/*.cl`: the first-order axiomatisation in CLIF, thirteen modules (universal-declaration, existence-instantiation, continuant-mereology, occurrent-mereology, temporal-region, order, spatial, spatiotemporal, material-entity, specific-dependency, generic-dependence, participation, history) and `temporalized-relations.cl` (byte-identical to `common-logic/profiles/temporalized-relations.cl`);
  * `21838-2/owl/bfo-core.ofn`: the OWL version (functional syntax);
  * `README.md`, `21838-2/README.md`, `21838-2/common-logic/README.md`, `21838-2/owl/README.md`, `21838-2/owl/profiles/README.md`, the temporal-extensions README, `reverse-vs-inverse.txt`, `bfo-2020-relations-table.csv`, `bfo-2020-terms.csv`: the accompanying documentation that states the relation between the versions;
  * also saved, not translated: `21838-2/model/model.cl` (claimed satisfying model), release notes, the OWL temporalized-relations profile, `contributions/allen-relation-definitions.cl`, `contrib/change/change.cl`.
* No errata page exists; issues are tracked on GitHub (not consulted).
* Method: the CLIF files were transcribed mechanically by a scratch script (`$DATA/semweb-audit-scratch/full/bfo/gen/gen.py`, which parses the s-expressions and writes one Lean definition per axiom, checking that each label is unique per module, that shared labels have identical formulas, and that arities agree); `bfo-core.ofn` likewise (`gen/genowl.py`). The output was read and spot-checked against the source.
* Lean: `Owl2Verify/SemWeb/Full/Bfo.lean` and the parts `Owl2Verify/SemWeb/Full/Bfo/{Signature, UniversalDeclaration, ExistenceInstantiation, ContinuantMereology, OccurrentMereology, TemporalRegion, Order, Spatial, Spatiotemporal, MaterialEntity, SpecificDependency, GenericDependence, Participation, History, Temporalized, OwlSyntax, OwlAxioms, Theory, Models, Bridge, OwlEntailProps, OwlEntailClasses, Checks, OwlSummary, Profile}.lean`. No earlier fragment module exists for BFO; no other `Full/` module is imported.

## Summary

* Inventory: 660 rows. Full: 647; simplified: 1; parameter: 0; omitted: 3; informative: 9. The rows are: 7 for the signature and file conventions; 328 distinct axioms of the thirteen core CLIF modules (342 occurrences: 14 labels appear in two modules and get one row); 37 definitions of the temporalized-relations profile; 36 class and 40 property declarations, 192 logical axioms, the semantics and 2 header/annotation rows for `bfo-core.ofn`; 17 rows for the README statements, documentation files and artefacts not translated.
* Lean: 7349 lines in 27 files, 289 theorems, 0 examples, 365 axiom definitions.
* Main results: every axiom of the thirteen modules and the profile is a Lean definition (`ax_<label>`), collected in `BFO2020` / `BFO2020T`; 191 of the 192 OWL axioms of `bfo-core.ofn` are proved to hold in the OWL interpretation induced by any first-order model (`bfo_core_owl_entailed`), under the reading stated in the repository (`rdf-type` per [fyy-1], OWL properties as the `-at-some-time` relations); the README class hierarchy agrees with both versions.
* The three most important limits: (1) consistency of the whole theory is not shown: `model.cl` (the repository's satisfying model) is not checked, and the degenerate model only shows that each module except existence-instantiation is satisfiable alone; (2) "valid just in case provable" is taken as semantic consequence, one direction only, and the OWL axiom `ObjectPropertyDomain(exists at, entity)` is not derived; (3) the OWL profile files (temporalized-relations OWL version, atemporal profile) are not translated; the Prover9 files, the PDFs and the natural-language definitions are copies or prose without further requirement.
* Possible specification defects found while translating: Observation 3 (the OWL domain axiom for `exists at` has no derivation we could find); the others are narrow.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 21838-2/README.md, common-logic/README.md | The first-order theory is the thirteen CLIF sub-theories of `common-logic/` | `BFO2020`, `coreModuleLabels` | full | one structure field per module |
| common-logic/*.cl | File structure `(cl:comment header (cl:ttl name (cl:text ...)))`, one `cl:comment` per axiom ending in a label `[abc-n]` | doc comment of each `ax_<label>`, `<Module>.labels` | full | labels and comments copied verbatim; label counts proved (`<Module>.labels_length`, `allCoreLabels_length`) |
| common-logic/*.cl | `cl:outdiscourse` declarations (predicate symbols are not individuals) | `Interp` (shallow embedding) | full | predicates are Lean predicates, not elements of `D`; every file declares exactly the predicates it uses (checked by script) |
| ISO/IEC 24707 (CLIF), as used | Untyped first-order semantics: nonempty universe, quantifiers over it, `=` as identity | `Interp D`, Lean `∀`/`∃`/`=` over `D` | full | nonemptiness is implied: `u : Universal → D` gives 35 elements; only the connectives the files use (`forall exists and or not if iff =`) are needed |
| common-logic/universal-declaration.cl | 35 universal names used as individual constants | `Universal`, `Interp.u`, `Universal.all` | full |  |
| common-logic/*.cl | 50 predicate symbols with their arities (time argument last) | `Interp` fields | full | arities read from use; consistent across all files (generator asserts) |
| common-logic/temporalized-relations.cl | 37 further predicate symbols of the profile | `TInterp` fields | full |  |
| common-logic/universal-declaration.cl | [ewm-1] role is a universal | `ax_ewm_1` | full |  |
| common-logic/universal-declaration.cl | [yhb-1] site is a universal | `ax_yhb_1` | full |  |
| common-logic/universal-declaration.cl | [kxo-1] object is a universal | `ax_kxo_1` | full |  |
| common-logic/universal-declaration.cl | [gki-1] history is a universal | `ax_gki_1` | full |  |
| common-logic/universal-declaration.cl | [bsm-1] process is a universal | `ax_bsm_1` | full |  |
| common-logic/universal-declaration.cl | [mit-1] quality is a universal | `ax_mit_1` | full |  |
| common-logic/universal-declaration.cl | [rym-1] function is a universal | `ax_rym_1` | full |  |
| common-logic/universal-declaration.cl | [spk-1] fiat-line is a universal | `ax_spk_1` | full |  |
| common-logic/universal-declaration.cl | [lkt-1] occurrent is a universal | `ax_lkt_1` | full |  |
| common-logic/universal-declaration.cl | [axs-1] continuant is a universal | `ax_axs_1` | full |  |
| common-logic/universal-declaration.cl | [rns-1] fiat-point is a universal | `ax_rns_1` | full |  |
| common-logic/universal-declaration.cl | [mld-1] disposition is a universal | `ax_mld_1` | full |  |
| common-logic/universal-declaration.cl | [ebw-1] fiat-surface is a universal | `ax_ebw_1` | full |  |
| common-logic/universal-declaration.cl | [rej-1] spatial-region is a universal | `ax_rej_1` | full |  |
| common-logic/universal-declaration.cl | [hru-1] material-entity is a universal | `ax_hru_1` | full |  |
| common-logic/universal-declaration.cl | [toj-1] temporal-region is a universal | `ax_toj_1` | full |  |
| common-logic/universal-declaration.cl | [csp-1] fiat-object-part is a universal | `ax_csp_1` | full |  |
| common-logic/universal-declaration.cl | [cqv-1] object-aggregate is a universal | `ax_cqv_1` | full |  |
| common-logic/universal-declaration.cl | [zqv-1] process-boundary is a universal | `ax_zqv_1` | full |  |
| common-logic/universal-declaration.cl | [bjs-1] temporal-instant is a universal | `ax_bjs_1` | full |  |
| common-logic/universal-declaration.cl | [zcc-1] immaterial-entity is a universal | `ax_zcc_1` | full |  |
| common-logic/universal-declaration.cl | [gpp-1] realizable-entity is a universal | `ax_gpp_1` | full |  |
| common-logic/universal-declaration.cl | [kuz-1] temporal-interval is a universal | `ax_kuz_1` | full |  |
| common-logic/universal-declaration.cl | [zrp-1] relational-quality is a universal | `ax_zrp_1` | full |  |
| common-logic/universal-declaration.cl | [mdh-1] spatiotemporal-region is a universal | `ax_mdh_1` | full |  |
| common-logic/universal-declaration.cl | [ufw-1] independent-continuant is a universal | `ax_ufw_1` | full |  |
| common-logic/universal-declaration.cl | [zvi-1] continuant-fiat-boundary is a universal | `ax_zvi_1` | full |  |
| common-logic/universal-declaration.cl | [zwl-1] one-dimensional-spatial-region is a universal | `ax_zwl_1` | full |  |
| common-logic/universal-declaration.cl | [whi-1] two-dimensional-spatial-region is a universal | `ax_whi_1` | full |  |
| common-logic/universal-declaration.cl | [qar-1] one-dimensional-temporal-region is a universal | `ax_qar_1` | full |  |
| common-logic/universal-declaration.cl | [vij-1] zero-dimensional-spatial-region is a universal | `ax_vij_1` | full |  |
| common-logic/universal-declaration.cl | [qiz-1] generically-dependent-continuant is a universal | `ax_qiz_1` | full |  |
| common-logic/universal-declaration.cl | [qov-1] three-dimensional-spatial-region is a universal | `ax_qov_1` | full |  |
| common-logic/universal-declaration.cl | [bau-1] zero-dimensional-temporal-region is a universal | `ax_bau_1` | full |  |
| common-logic/universal-declaration.cl | [wda-1] specifically-dependent-continuant is a universal | `ax_wda_1` | full |  |
| common-logic/universal-declaration.cl | [qkp-1] universals are not particulars | `ax_qkp_1` | full |  |
| common-logic/universal-declaration.cl | [zuj-1] history is subclass of process | `ax_zuj_1` | full |  |
| common-logic/universal-declaration.cl | [lso-1] process is subclass of occurrent | `ax_lso_1` | full |  |
| common-logic/universal-declaration.cl | [bwk-2] disposition, role are mutually disjoint | `ax_bwk_2` | full |  |
| common-logic/universal-declaration.cl | [lnj-1] function is subclass of disposition | `ax_lnj_1` | full |  |
| common-logic/universal-declaration.cl | [vbm-1] object is subclass of material-entity | `ax_vbm_1` | full |  |
| common-logic/universal-declaration.cl | [tcp-1] role is subclass of realizable-entity | `ax_tcp_1` | full |  |
| common-logic/universal-declaration.cl | [tcd-1] site is subclass of immaterial-entity | `ax_tcd_1` | full |  |
| common-logic/universal-declaration.cl | [njq-1] If something is an instance of temporal region at t, then t is part of that temporal region | `ax_njq_1` | full | also stated in `temporal-region.cl` (identical formula, checked by the generator) |
| common-logic/universal-declaration.cl | [wrf-2] continuant, occurrent are mutually disjoint | `ax_wrf_2` | full |  |
| common-logic/universal-declaration.cl | [ejl-1] temporal-region is subclass of occurrent | `ax_ejl_1` | full |  |
| common-logic/universal-declaration.cl | [xot-1] process-boundary is subclass of occurrent | `ax_xot_1` | full |  |
| common-logic/universal-declaration.cl | [taj-1] relational-quality is subclass of quality | `ax_taj_1` | full |  |
| common-logic/universal-declaration.cl | [ksk-2] quality, realizable-entity are mutually disjoint | `ax_ksk_2` | full |  |
| common-logic/universal-declaration.cl | [fxd-1] disposition is subclass of realizable-entity | `ax_fxd_1` | full |  |
| common-logic/universal-declaration.cl | [les-1] spatiotemporal-region is subclass of occurrent | `ax_les_1` | full |  |
| common-logic/universal-declaration.cl | [lal-1] fiat-object-part is subclass of material-entity | `ax_lal_1` | full |  |
| common-logic/universal-declaration.cl | [fda-1] object-aggregate is subclass of material-entity | `ax_fda_1` | full |  |
| common-logic/universal-declaration.cl | [bre-1] spatial-region is subclass of immaterial-entity | `ax_bre_1` | full |  |
| common-logic/universal-declaration.cl | [wyq-1] independent-continuant is subclass of continuant | `ax_wyq_1` | full |  |
| common-logic/universal-declaration.cl | [dhy-1] fiat-line is subclass of continuant-fiat-boundary | `ax_dhy_1` | full |  |
| common-logic/universal-declaration.cl | [xlm-1] fiat-point is subclass of continuant-fiat-boundary | `ax_xlm_1` | full |  |
| common-logic/universal-declaration.cl | [sij-2] material-entity, immaterial-entity are mutually disjoint | `ax_sij_2` | full |  |
| common-logic/universal-declaration.cl | [kfj-1] fiat-surface is subclass of continuant-fiat-boundary | `ax_kfj_1` | full |  |
| common-logic/universal-declaration.cl | [faf-1] material-entity is subclass of independent-continuant | `ax_faf_1` | full |  |
| common-logic/universal-declaration.cl | [bzp-1] immaterial-entity is subclass of independent-continuant | `ax_bzp_1` | full |  |
| common-logic/universal-declaration.cl | [nbm-1] quality is subclass of specifically-dependent-continuant | `ax_nbm_1` | full |  |
| common-logic/universal-declaration.cl | [tgs-1] continuant-fiat-boundary is subclass of immaterial-entity | `ax_tgs_1` | full |  |
| common-logic/universal-declaration.cl | [zyw-1] generically-dependent-continuant is subclass of continuant | `ax_zyw_1` | full |  |
| common-logic/universal-declaration.cl | [dhv-1] specifically-dependent-continuant is subclass of continuant | `ax_dhv_1` | full |  |
| common-logic/universal-declaration.cl | [fzn-1] one-dimensional-spatial-region is subclass of spatial-region | `ax_fzn_1` | full |  |
| common-logic/universal-declaration.cl | [abo-1] two-dimensional-spatial-region is subclass of spatial-region | `ax_abo_1` | full |  |
| common-logic/universal-declaration.cl | [abh-1] zero-dimensional-spatial-region is subclass of spatial-region | `ax_abh_1` | full |  |
| common-logic/universal-declaration.cl | [fpd-1] one-dimensional-temporal-region is subclass of temporal-region | `ax_fpd_1` | full |  |
| common-logic/universal-declaration.cl | [apt-1] three-dimensional-spatial-region is subclass of spatial-region | `ax_apt_1` | full |  |
| common-logic/universal-declaration.cl | [pvu-1] zero-dimensional-temporal-region is subclass of temporal-region | `ax_pvu_1` | full |  |
| common-logic/universal-declaration.cl | [bjp-1] temporal-instant is subclass of zero-dimensional-temporal-region | `ax_bjp_1` | full |  |
| common-logic/universal-declaration.cl | [fye-1] temporal-interval is subclass of one-dimensional-temporal-region | `ax_fye_1` | full |  |
| common-logic/universal-declaration.cl | [vgn-1] Entity is either universal or particular, so not all are instantiated. Instead make a predicate 'entity' analogous to particular universal | `ax_vgn_1` | full |  |
| common-logic/universal-declaration.cl | [qix-1] realizable-entity is subclass of specifically-dependent-continuant | `ax_qix_1` | full |  |
| common-logic/universal-declaration.cl | [hxo-1] If something is a role at any time then as long as it exists it is a role. | `ax_hxo_1` | full |  |
| common-logic/universal-declaration.cl | [txn-1] If something is a site at any time then as long as it exists it is a site. | `ax_txn_1` | full |  |
| common-logic/universal-declaration.cl | [zkj-2] one-dimensional-temporal-region, zero-dimensional-temporal-region are mutually disjoint | `ax_zkj_2` | full |  |
| common-logic/universal-declaration.cl | [jdo-1] If something is a quality at any time then as long as it exists it is a quality. | `ax_jdo_1` | full |  |
| common-logic/universal-declaration.cl | [hww-1] If something is a function at any time then as long as it exists it is a function. | `ax_hww_1` | full |  |
| common-logic/universal-declaration.cl | [ylr-1] If something is a fiat-line at any time then as long as it exists it is a fiat-line. | `ax_ylr_1` | full |  |
| common-logic/universal-declaration.cl | [ghs-1] If something is a continuant at any time then as long as it exists it is a continuant. | `ax_ghs_1` | full |  |
| common-logic/universal-declaration.cl | [cqf-1] If something is a fiat-point at any time then as long as it exists it is a fiat-point. | `ax_cqf_1` | full |  |
| common-logic/universal-declaration.cl | [ijx-1] If something is a disposition at any time then as long as it exists it is a disposition. | `ax_ijx_1` | full |  |
| common-logic/universal-declaration.cl | [dyv-1] If something is a fiat-surface at any time then as long as it exists it is a fiat-surface. | `ax_dyv_1` | full |  |
| common-logic/universal-declaration.cl | [thk-1] If something is a spatial-region at any time then as long as it exists it is a spatial-region. | `ax_thk_1` | full |  |
| common-logic/universal-declaration.cl | [opd-1] If something is a material-entity at any time then as long as it exists it is a material-entity. | `ax_opd_1` | full |  |
| common-logic/universal-declaration.cl | [ayr-2] No occurrent changes type during its existence | `ax_ayr_2` | full |  |
| common-logic/universal-declaration.cl | [nlc-1] If something is a immaterial-entity at any time then as long as it exists it is a immaterial-entity. | `ax_nlc_1` | full |  |
| common-logic/universal-declaration.cl | [gsg-1] If something is a realizable-entity at any time then as long as it exists it is a realizable-entity. | `ax_gsg_1` | full |  |
| common-logic/universal-declaration.cl | [jyh-1] If something is a relational-quality at any time then as long as it exists it is a relational-quality. | `ax_jyh_1` | full |  |
| common-logic/universal-declaration.cl | [otk-1] If something is a independent-continuant at any time then as long as it exists it is a independent-continuant. | `ax_otk_1` | full |  |
| common-logic/universal-declaration.cl | [yuh-1] If something is a continuant-fiat-boundary at any time then as long as it exists it is a continuant-fiat-boundary. | `ax_yuh_1` | full |  |
| common-logic/universal-declaration.cl | [bld-1] If something is a one-dimensional-spatial-region at any time then as long as it exists it is a one-dimensional-spatial-region. | `ax_bld_1` | full |  |
| common-logic/universal-declaration.cl | [uld-1] If something is a two-dimensional-spatial-region at any time then as long as it exists it is a two-dimensional-spatial-region. | `ax_uld_1` | full |  |
| common-logic/universal-declaration.cl | [vsa-1] If something is a zero-dimensional-spatial-region at any time then as long as it exists it is a zero-dimensional-spatial-region. | `ax_vsa_1` | full |  |
| common-logic/universal-declaration.cl | [iup-1] If something is a generically-dependent-continuant at any time then as long as it exists it is a generically-dependent-continuant. | `ax_iup_1` | full |  |
| common-logic/universal-declaration.cl | [qpr-1] If something is a three-dimensional-spatial-region at any time then as long as it exists it is a three-dimensional-spatial-region. | `ax_qpr_1` | full |  |
| common-logic/universal-declaration.cl | [hke-1] If something is a specifically-dependent-continuant at any time then as long as it exists it is a specifically-dependent-continuant. | `ax_hke_1` | full |  |
| common-logic/universal-declaration.cl | [sjf-1] fiat-surface, fiat-line, fiat-point are mutually disjoint | `ax_sjf_1` | full |  |
| common-logic/universal-declaration.cl | [twc-1] site, spatial-region, continuant-fiat-boundary are mutually disjoint | `ax_twc_1` | full |  |
| common-logic/universal-declaration.cl | [cig-1] specifically-dependent-continuant, independent-continuant, generically-dependent-continuant are mutually disjoint | `ax_cig_1` | full |  |
| common-logic/universal-declaration.cl | [mem-1] process, spatiotemporal-region, process-boundary, temporal-region are mutually disjoint | `ax_mem_1` | full |  |
| common-logic/universal-declaration.cl | [xtf-1] continuant, material-entity, object, fiat-object-part, object-aggregate, site, immaterial-entity, continuant-fiat-boundary, fiat-surface, fiat-line, fiat-point, spatial-region, three-dimensional-spatial-region, two-dimensional-spatial-region, one-dimensional-spatial-region, zero-dimensional-spatial-region, independent-continuant, generically-dependent-continuant, specifically-dependent-continuant, quality, relational-quality, function, disposition, realizable-entity, role, occurrent, process, process-boundary, temporal-region, zero-dimensional-temporal-region, temporal-instant, one-dimensional-temporal-region, temporal-interval, history, spatiotemporal-region are all different | `ax_xtf_1` | full | conjunction of 595 inequalities transcribed as the same conjunction indexed by `xtf_1_pairs` (a nested `∧` of that size exceeds elaboration depth); `xtf_1_iff_injective` |
| common-logic/universal-declaration.cl | [luc-1] zero-dimensional-spatial-region, one-dimensional-spatial-region, two-dimensional-spatial-region, three-dimensional-spatial-region are mutually disjoint | `ax_luc_1` | full |  |
| common-logic/existence-instantiation.cl | [nmq-1] Particulars exist at some time | `ax_nmq_1` | full |  |
| common-logic/existence-instantiation.cl | [mbf-1] Every universal is instantiated at least once | `ax_mbf_1` | full |  |
| common-logic/existence-instantiation.cl | [uns-1] exists-at is dissective on first argument when it is a continuant | `ax_uns_1` | full | also stated in `continuant-mereology.cl` (identical formula, checked by the generator) |
| common-logic/existence-instantiation.cl | [qaf-1] instance-of is dissective on third argument, a temporal region | `ax_qaf_1` | full | also stated in `temporal-region.cl` (identical formula, checked by the generator) |
| common-logic/existence-instantiation.cl | [oap-1] Relata of exists-at are particulars. | `ax_oap_1` | full |  |
| common-logic/existence-instantiation.cl | [lqn-1] Relata of instance-of are particular, universal, temporal-region. | `ax_lqn_1` | full |  |
| common-logic/existence-instantiation.cl | [nis-1] There is always something that exists | `ax_nis_1` | full |  |
| common-logic/existence-instantiation.cl | [zuw-1] if m is a material entity, then there is some one-dimensional temporal region during which m exists | `ax_zuw_1` | full |  |
| common-logic/existence-instantiation.cl | [bee-1] If you exist you instantiate a universal and vice-versa | `ax_bee_1` | full |  |
| common-logic/continuant-mereology.cl | [eld-1] continuant-part-of and has-continuant-part are inverse relations | `ax_eld_1` | full |  |
| common-logic/continuant-mereology.cl | [mcd-1] All independent continuants are continuant part of themselves | `ax_mcd_1` | full |  |
| common-logic/continuant-mereology.cl | [hpm-1] proper-continuant-part-of and has-proper-continuant-part are inverse relations | `ax_hpm_1` | full |  |
| common-logic/continuant-mereology.cl | [jgo-1] A fiat point has no parts other than itself | `ax_jgo_1` | full |  |
| common-logic/continuant-mereology.cl | [mqp-1] continuant-part-of is dissective on third argument, a temporal region | `ax_mqp_1` | full |  |
| common-logic/continuant-mereology.cl | [jqd-1] If a has-continuant-part b then if a is an instance of fiat-point then b is an instance of fiat-point | `ax_jqd_1` | full |  |
| common-logic/continuant-mereology.cl | [kbr-2] If a continuant-part-of b then if a is an instance of spatial-region then b is an instance of spatial-region, and vice-versa | `ax_kbr_2` | full |  |
| common-logic/continuant-mereology.cl | [sls-1] x proper continuant part of y means x is a continuant part of y but y is not continuant part of x | `ax_sls_1` | full |  |
| common-logic/continuant-mereology.cl | [vjv-1] proper-continuant-part-of is dissective on third argument, a temporal region | `ax_vjv_1` | full |  |
| common-logic/continuant-mereology.cl | [dok-1] If a continuant-part-of b then if a is an instance of material-entity then b is an instance of material-entity | `ax_dok_1` | full |  |
| common-logic/continuant-mereology.cl | [ysp-1] If a has-continuant-part b then if a is an instance of fiat-surface then b is an instance of continuant-fiat-boundary | `ax_ysp_1` | full |  |
| common-logic/continuant-mereology.cl | [cez-2] If a continuant-part-of b then if a is an instance of independent-continuant then b is an instance of independent-continuant, and vice-versa | `ax_cez_2` | full |  |
| common-logic/continuant-mereology.cl | [fzg-1] If a has-continuant-part b then if a is an instance of three-dimensional-spatial-region then b is an instance of spatial-region | `ax_fzg_1` | full |  |
| common-logic/continuant-mereology.cl | [ixo-1] If a has-continuant-part b then if a is an instance of continuant-fiat-boundary then b is an instance of continuant-fiat-boundary | `ax_ixo_1` | full |  |
| common-logic/continuant-mereology.cl | [izr-1] If a continuant-part-of b then if a is an instance of site then b is an instance of site or material-entity | `ax_izr_1` | full |  |
| common-logic/continuant-mereology.cl | [plp-1] continuant-part-of is transitive at a time | `ax_plp_1` | full |  |
| common-logic/continuant-mereology.cl | [bdd-1] continuant-part-of is time indexed and has domain: continuant and range: continuant | `ax_bdd_1` | full |  |
| common-logic/continuant-mereology.cl | [cwp-1] If a has-continuant-part b then if a is an instance of fiat-line then b is an instance of fiat-line or fiat-point | `ax_cwp_1` | full |  |
| common-logic/continuant-mereology.cl | [mjj-1] If a has-continuant-part b then if a is an instance of site then b is an instance of site or continuant-fiat-boundary | `ax_mjj_1` | full |  |
| common-logic/continuant-mereology.cl | [kte-1] proper-continuant-part-of is time indexed and has domain: continuant and range: continuant | `ax_kte_1` | full |  |
| common-logic/continuant-mereology.cl | [bfv-1] If a has-continuant-part b then if a is an instance of zero-dimensional-spatial-region then b is an instance of zero-dimensional-spatial-region | `ax_bfv_1` | full |  |
| common-logic/continuant-mereology.cl | [xpg-1] proper-continuant-part-of is transitive at a time | `ax_xpg_1` | full |  |
| common-logic/continuant-mereology.cl | [kcq-2] A fiat line occupies a one-dimensional spatial region | `ax_kcq_2` | full |  |
| common-logic/continuant-mereology.cl | [alm-2] A fiat point occupies a zero-dimensional spatial region | `ax_alm_2` | full |  |
| common-logic/continuant-mereology.cl | [fpl-2] A fiat surface occupies a two-dimensional spatial region | `ax_fpl_2` | full |  |
| common-logic/continuant-mereology.cl | [mic-1] If a has-continuant-part b then if a is an instance of material-entity then b is an instance of site or continuant-fiat-boundary or material-entity | `ax_mic_1` | full |  |
| common-logic/continuant-mereology.cl | [wne-1] If a has-continuant-part b then if a is an instance of one-dimensional-spatial-region then b is an instance of one-dimensional-spatial-region or zero-dimensional-spatial-region | `ax_wne_1` | full |  |
| common-logic/continuant-mereology.cl | [qfe-1] The dimensionality of the region of something occupying a one dimensional spatial region does not change | `ax_qfe_1` | full |  |
| common-logic/continuant-mereology.cl | [dor-1] The dimensionality of the region of something occupying a two dimensional spatial region does not change | `ax_dor_1` | full |  |
| common-logic/continuant-mereology.cl | [fok-1] The dimensionality of the region of something occupying a zero dimensional spatial region does not change | `ax_fok_1` | full |  |
| common-logic/continuant-mereology.cl | [rlf-1] The dimensionality of the region of something occupying a three dimensional spatial region does not change | `ax_rlf_1` | full |  |
| common-logic/continuant-mereology.cl | [adm-1] If a material entity has a proper part, then at least one of its proper parts is not an immaterial entity | `ax_adm_1` | full | also stated in `material-entity.cl` (identical formula, checked by the generator) |
| common-logic/continuant-mereology.cl | [hbn-1] If a has-continuant-part b then if a is an instance of two-dimensional-spatial-region then b is an instance of two-dimensional-spatial-region or one-dimensional-spatial-region or zero-dimensional-spatial-region | `ax_hbn_1` | full |  |
| common-logic/continuant-mereology.cl | [tab-1] If at any time that two non-object aggregates exist each is part of the other, then they are identical | `ax_tab_1` | full |  |
| common-logic/continuant-mereology.cl | [glc-3] If at all times that two object-aggregates exist each is part of the other, then they are identical | `ax_glc_3` | full |  |
| common-logic/continuant-mereology.cl | [fyf-2] the continuant parthood relation satisfies weak supplementation | `ax_fyf_2` | full |  |
| common-logic/continuant-mereology.cl | [gzr-1] continuant-part-of has a unique product at a time | `ax_gzr_1` | full |  |
| common-logic/occurrent-mereology.cl | [yvi-1] occurrent-part-of and has-occurrent-part are inverse relations | `ax_yvi_1` | full |  |
| common-logic/occurrent-mereology.cl | [wim-1] proper-occurrent-part-of and has-proper-occurrent-part are inverse relations | `ax_wim_1` | full |  |
| common-logic/occurrent-mereology.cl | [hbj-1] All occurrents are occurrent-part-of themselves | `ax_hbj_1` | full |  |
| common-logic/occurrent-mereology.cl | [xlu-1] occurrent-part-of is antisymmetric | `ax_xlu_1` | full |  |
| common-logic/occurrent-mereology.cl | [okr-1] A proper occurrent part of b means a is an occurrent part of b and a is not the same as b | `ax_okr_1` | full |  |
| common-logic/occurrent-mereology.cl | [kad-1] occurrent-part-of is transitive | `ax_kad_1` | full |  |
| common-logic/occurrent-mereology.cl | [ybr-1] If one occurrent is part of another, then the temporal region on which the former projects is a part of the temporal region on which the latter projects | `ax_ybr_1` | full |  |
| common-logic/occurrent-mereology.cl | [gjl-2] If a occurrent-part-of b then if a is an instance of temporal-region then b is an instance of temporal-region, and vice-versa | `ax_gjl_2` | full |  |
| common-logic/occurrent-mereology.cl | [zmr-1] occurrent-part-of has domain occurrent and range occurrent | `ax_zmr_1` | full |  |
| common-logic/occurrent-mereology.cl | [csk-1] If a occurrent-part-of b then if a is an instance of process then b is an instance of process | `ax_csk_1` | full |  |
| common-logic/occurrent-mereology.cl | [ees-1] proper-temporal-part-of has domain occurrent and range occurrent | `ax_ees_1` | full |  |
| common-logic/occurrent-mereology.cl | [yhc-1] proper-occurrent-part-of has domain occurrent and range occurrent | `ax_yhc_1` | full |  |
| common-logic/occurrent-mereology.cl | [aff-1] every process has a process boundary | `ax_aff_1` | full |  |
| common-logic/occurrent-mereology.cl | [cmy-2] definition of temporal part for temporal regions | `ax_cmy_2` | full |  |
| common-logic/occurrent-mereology.cl | [hdk-1] If a has-occurrent-part b then if a is an instance of process-boundary then b is an instance of process-boundary | `ax_hdk_1` | full |  |
| common-logic/occurrent-mereology.cl | [myl-1] If a occurrent-part-of b then if a is an instance of spatiotemporal-region then b is an instance of spatiotemporal-region, and vice-versa | `ax_myl_1` | full |  |
| common-logic/occurrent-mereology.cl | [ccz-1] If a has-occurrent-part b then if a is an instance of process then b is an instance of process or process-boundary | `ax_ccz_1` | full |  |
| common-logic/occurrent-mereology.cl | [ptm-1] If a occurrent-part-of b then if a is an instance of process-boundary then b is an instance of process or process-boundary | `ax_ptm_1` | full |  |
| common-logic/occurrent-mereology.cl | [esh-2] a process boundary is any temporal part of a process that has no proper temporal parts. | `ax_esh_2` | full |  |
| common-logic/occurrent-mereology.cl | [hpc-1] occurrent-part-of has a unique product | `ax_hpc_1` | full |  |
| common-logic/occurrent-mereology.cl | [qsp-1] At least one process boundary needs to be at the first or last instant of the process it bounds | `ax_qsp_1` | full |  |
| common-logic/occurrent-mereology.cl | [eom-2] b temporal part c (both spatiotemporal regions) iff b temporal projection is part of c's temporal projection, and for all parts of b's existence, if it spatially-projects-onto s at that time, then so does c | `ax_eom_2` | full |  |
| common-logic/occurrent-mereology.cl | [txf-1] Two spatiotemporal regions are parts when they are temporal parts and their spatial projects are always parts | `ax_txf_1` | full |  |
| common-logic/temporal-region.cl | [wal-1] has-last-instant and last-instant-of are inverse relations | `ax_wal_1` | full |  |
| common-logic/temporal-region.cl | [bon-1] has-first-instant and first-instant-of are inverse relations | `ax_bon_1` | full |  |
| common-logic/temporal-region.cl | [boo-1] temporal-part-of and has-temporal-part are inverse relations | `ax_boo_1` | full |  |
| common-logic/temporal-region.cl | [bal-1] temporal-part-of for occurrents implies occurrent-part-of | `ax_bal_1` | full |  |
| common-logic/temporal-region.cl | [dbc-1] proper-temporal-part-of and has-proper-temporal-part are inverse relations | `ax_dbc_1` | full |  |
| common-logic/temporal-region.cl | [bvr-1] All occurrents are temporal parts of themselves | `ax_bvr_1` | full |  |
| common-logic/temporal-region.cl | [zdq-1] temporal-part-of is antisymmetric | `ax_zdq_1` | full |  |
| common-logic/temporal-region.cl | [aqu-1] proper-temporal-part-of is asymmetric | `ax_aqu_1` | full |  |
| common-logic/temporal-region.cl | [ogd-1] has-last-instant is functional on second argument | `ax_ogd_1` | full |  |
| common-logic/temporal-region.cl | [fwf-1] has-first-instant is functional on second argument | `ax_fwf_1` | full |  |
| common-logic/temporal-region.cl | [aeu-1] a proper temporal part of b means a is a temporal part of b and b a is not the same as b | `ax_aeu_1` | full |  |
| common-logic/temporal-region.cl | [pir-2] The only part of a temporal instant is itself | `ax_pir_2` | full |  |
| common-logic/temporal-region.cl | [bfq-1] temporal-part-of is transitive | `ax_bfq_1` | full |  |
| common-logic/temporal-region.cl | [nfo-1] The first and last time points for an instant are the instant itself | `ax_nfo_1` | full |  |
| common-logic/temporal-region.cl | [mjn-2] If a temporal-part-of b then if a is an instance of temporal-region then b is an instance of temporal-region, and vice-versa | `ax_mjn_2` | full |  |
| common-logic/temporal-region.cl | [jtk-2] has-last-instant has domain temporal-region and range temporal-instant | `ax_jtk_2` | full |  |
| common-logic/temporal-region.cl | [mns-1] proper-temporal-part-of is transitive | `ax_mns_1` | full |  |
| common-logic/temporal-region.cl | [fwk-2] has-first-instant has domain temporal-region and range temporal-instant | `ax_fwk_2` | full |  |
| common-logic/temporal-region.cl | [qqv-1] If the last instant of a temporal region precedes the first instant of another, then the first region precedes the second | `ax_qqv_1` | full | also stated in `order.cl` (identical formula, checked by the generator) |
| common-logic/temporal-region.cl | [daf-1] any temporal region has a first and last instant | `ax_daf_1` | full |  |
| common-logic/temporal-region.cl | [mvd-1] All temporal regions are part of a temporal interval | `ax_mvd_1` | full |  |
| common-logic/temporal-region.cl | [ruj-1] temporal-part-of has domain occurrent and range occurrent | `ax_ruj_1` | full |  |
| common-logic/temporal-region.cl | [rzv-1] First instant of a temporal region that is not an instant precedes last instant | `ax_rzv_1` | full | also stated in `order.cl` (identical formula, checked by the generator) |
| common-logic/temporal-region.cl | [miz-1] If one temporal region precedes another then the first last time point precedes the second first time point | `ax_miz_1` | full | also stated in `order.cl` (identical formula, checked by the generator) |
| common-logic/temporal-region.cl | [jhe-2] A one-dimensional temporal region has at least one interval as part | `ax_jhe_2` | full |  |
| common-logic/temporal-region.cl | [mei-2] If a temporal-part-of b then if a is an instance of one-dimensional-temporal-region then b is an instance of one-dimensional-temporal-region | `ax_mei_2` | full |  |
| common-logic/temporal-region.cl | [bnt-2] If a has-temporal-part b then if a is an instance of zero-dimensional-temporal-region then b is an instance of zero-dimensional-temporal-region | `ax_bnt_2` | full |  |
| common-logic/temporal-region.cl | [qnf-1] temporal instants are totally ordered | `ax_qnf_1` | full | also stated in `order.cl` (identical formula, checked by the generator) |
| common-logic/temporal-region.cl | [hgs-1] temporal-region is the union of zero-dimensional-temporal-region and one-dimensional-temporal-region | `ax_hgs_1` | full |  |
| common-logic/temporal-region.cl | [nhd-3] The last temporal instant is such that every part of the interval that doesn't have the last instant as part precedes it | `ax_nhd_3` | full |  |
| common-logic/temporal-region.cl | [ixz-2] The first temporal instant is such that it precedes every part of the interval that doesn't have the first instant as part | `ax_ixz_2` | full |  |
| common-logic/temporal-region.cl | [tvx-3] temporal regions are instances at themselves | `ax_tvx_3` | full |  |
| common-logic/temporal-region.cl | [suk-1] If the last instant of a temporal region is the first instant of another, the first region precedes the second | `ax_suk_1` | full | also stated in `order.cl` (identical formula, checked by the generator) |
| common-logic/temporal-region.cl | [eeg-2] If a has-temporal-part b then if a is an instance of one-dimensional-temporal-region then b is an instance of one-dimensional-temporal-region or zero-dimensional-temporal-region | `ax_eeg_2` | full |  |
| common-logic/temporal-region.cl | [acg-1] A last instant is either part of an extended region or is preceded by it | `ax_acg_1` | full | also stated in `order.cl` (identical formula, checked by the generator) |
| common-logic/temporal-region.cl | [qga-1] A first instant is either part of an extended region or precedes it | `ax_qga_1` | full | also stated in `order.cl` (identical formula, checked by the generator) |
| common-logic/temporal-region.cl | [owb-1] If two temporal intervals do not overlap then one of them precedes the other | `ax_owb_1` | full | also stated in `order.cl` (identical formula, checked by the generator) |
| common-logic/temporal-region.cl | [ekm-1] intervals have no internal gaps | `ax_ekm_1` | full |  |
| common-logic/temporal-region.cl | [vbw-1] temporal-part-of has weak-supplementation | `ax_vbw_1` | full |  |
| common-logic/temporal-region.cl | [zlp-1] any temporal instant that precedes the last instant of an interval and which is preceded by the first instant is part of the interval | `ax_zlp_1` | full |  |
| common-logic/temporal-region.cl | [xkl-1] two intervals are identical if their first and last instants are the same and if an instant is part of one of the intervals it is also part of the other | `ax_xkl_1` | full |  |
| common-logic/temporal-region.cl | [wsg-2] temporal-part-of has unique-product | `ax_wsg_2` | full |  |
| common-logic/temporal-region.cl | [nui-1] An interval has no gaps | `ax_nui_1` | full |  |
| common-logic/temporal-region.cl | [cop-1] intervals have no gaps - strong version - every two instants without another in between bound an interval | `ax_cop_1` | full |  |
| common-logic/order.cl | [tib-1] precedes and preceded-by are inverse relations | `ax_tib_1` | full |  |
| common-logic/order.cl | [hew-1] precedes is antisymmetric | `ax_hew_1` | full |  |
| common-logic/order.cl | [ctz-1] precedes is transitive | `ax_ctz_1` | full |  |
| common-logic/order.cl | [sen-1] precedes has domain occurrent and range occurrent | `ax_sen_1` | full |  |
| common-logic/order.cl | [wix-1] If you are part of something that precedes something else, you also precede it | `ax_wix_1` | full |  |
| common-logic/order.cl | [aou-1] if one occurrent precedes another then they do not overlap temporally | `ax_aou_1` | full |  |
| common-logic/order.cl | [wff-1] If you temporally occupy part of something that precedes something else, you also precede it | `ax_wff_1` | full |  |
| common-logic/order.cl | [duz-1] If two processes that occupy temporal intervals do not overlap, one of them precedes the other | `ax_duz_1` | full |  |
| common-logic/spatial.cl | [uys-1] occurs-in and environs are inverse relations | `ax_uys_1` | full |  |
| common-logic/spatial.cl | [kaw-1] located-in and location-of are inverse relations | `ax_kaw_1` | full |  |
| common-logic/spatial.cl | [jil-1] occurs-in is dissective on first argument when it is an occurrent | `ax_jil_1` | full |  |
| common-logic/spatial.cl | [dxv-1] If a process (or process-boundary) occurs in a continuant, that continuant exists at least as long as the process does | `ax_dxv_1` | full |  |
| common-logic/spatial.cl | [put-1] located-in is dissective on third argument, a temporal region | `ax_put_1` | full |  |
| common-logic/spatial.cl | [evu-1] located-in is a lower bound on second argument | `ax_evu_1` | full |  |
| common-logic/spatial.cl | [wty-1] located-in is dissective on first argument when it is a continuant | `ax_wty_1` | full |  |
| common-logic/spatial.cl | [zls-1] occupies-spatial-region is functional on second argument | `ax_zls_1` | full |  |
| common-logic/spatial.cl | [csx-1] occupies-spatial-region is functional on first argument | `ax_csx_1` | full |  |
| common-logic/spatial.cl | [mud-1] occupies-spatial-region is dissective on third argument, a temporal region | `ax_mud_1` | full |  |
| common-logic/spatial.cl | [ivt-1] spatially-projects-onto is dissective on third argument, a temporal region | `ax_ivt_1` | full |  |
| common-logic/spatial.cl | [ets-1] located-in is transitive at a time | `ax_ets_1` | full |  |
| common-logic/spatial.cl | [wte-1] If a location-of b then if a is an instance of continuant-fiat-boundary then b is an instance of continuant-fiat-boundary | `ax_wte_1` | full |  |
| common-logic/spatial.cl | [czc-2] If a process occurs in c then it occurs in any place that c is part of at least as long as p exists | `ax_czc_2` | full |  |
| common-logic/spatial.cl | [xcx-1] All spatial regions are part of a 3-dimensional spatial region | `ax_xcx_1` | full |  |
| common-logic/spatial.cl | [mlb-2] spatial regions don't change what they are part of. | `ax_mlb_2` | full |  |
| common-logic/spatial.cl | [hpz-1] Material entities occupy three dimensional spatial regions | `ax_hpz_1` | full |  |
| common-logic/spatial.cl | [uas-1] If something is located in something else then the region of the first is part of the region of the second | `ax_uas_1` | full |  |
| common-logic/spatial.cl | [tfw-1] occurs-in has domain process or process-boundary  and range material-entity or site | `ax_tfw_1` | full |  |
| common-logic/spatial.cl | [lzw-1] occupies-spatial-region is time indexed and has domain: independent-continuant but not spatial-region and range: spatial-region | `ax_lzw_1` | full |  |
| common-logic/spatial.cl | [bao-1] If there are two independent continuants that are not spatial regions, and one is part of the other, then it is located in the other | `ax_bao_1` | full |  |
| common-logic/spatial.cl | [wnm-1] spatial-region is the union of zero-dimensional-spatial-region, one-dimensional-spatial-region, two-dimensional-spatial-region, and three-dimensional-spatial-region | `ax_wnm_1` | full |  |
| common-logic/spatial.cl | [scr-1] No two material entities occupy the same space unless they coincide | `ax_scr_1` | full |  |
| common-logic/spatial.cl | [bge-1] located-in is time indexed and has domain: independent-continuant but not spatial-region and range: independent-continuant but not spatial-region | `ax_bge_1` | full |  |
| common-logic/spatial.cl | [grv-1] at all times t, there's a part of t when c occupies-spatial-region r iff every part of c occupies a part of r, and there isn't a smaller part of r that c occupies. | `ax_grv_1` | full |  |
| common-logic/spatiotemporal.cl | [bmc-1] If something occupies a temporal region, then it exists at that region | `ax_bmc_1` | full |  |
| common-logic/spatiotemporal.cl | [jqz-1] exists-at is a lower bound on first argument | `ax_jqz_1` | full |  |
| common-logic/spatiotemporal.cl | [wzd-1] occupies-temporal-region is functional on second argument | `ax_wzd_1` | full |  |
| common-logic/spatiotemporal.cl | [jtq-1] temporally-projects-onto is functional on second argument | `ax_jtq_1` | full |  |
| common-logic/spatiotemporal.cl | [fdb-1] spatially-projects-onto is functional on second argument | `ax_fdb_1` | full |  |
| common-logic/spatiotemporal.cl | [uqt-1] occupies-spatiotemporal-region is functional on second argument | `ax_uqt_1` | full |  |
| common-logic/spatiotemporal.cl | [yex-2] If a process occurs in c then it occurs in any place that c is located in at least as long as p exists | `ax_yex_2` | full |  |
| common-logic/spatiotemporal.cl | [uqb-1] If a occupies-spatial-region b then if a is an instance of site then b is an instance of three-dimensional-spatial-region | `ax_uqb_1` | full |  |
| common-logic/spatiotemporal.cl | [cur-1] The temporal region during which a process occurs is the same as that which the spatiotemporal region the process occupies temporally projects onto | `ax_cur_1` | full |  |
| common-logic/spatiotemporal.cl | [cvr-2] temporally-projects-onto has domain spatiotemporal-region and range temporal-region | `ax_cvr_2` | full |  |
| common-logic/spatiotemporal.cl | [ocw-1] If a occupies-spatial-region b then if a is an instance of material-entity then b is an instance of three-dimensional-spatial-region | `ax_ocw_1` | full |  |
| common-logic/spatiotemporal.cl | [atz-1] A process boundary occupies a spatiotemporal instant | `ax_atz_1` | full |  |
| common-logic/spatiotemporal.cl | [qyy-1] for every process or process boundary there's a corresponding spatiotemporal region that it occupies | `ax_qyy_1` | full |  |
| common-logic/spatiotemporal.cl | [scq-1] Spatiotemporal regions always project on to some temporal region | `ax_scq_1` | full |  |
| common-logic/spatiotemporal.cl | [xco-2] Every temporal region is a projection from a spatiotemporal region | `ax_xco_2` | full |  |
| common-logic/spatiotemporal.cl | [blj-1] spatially-projects-onto is time indexed and has domain: spatiotemporal-region and range: spatial-region | `ax_blj_1` | full |  |
| common-logic/spatiotemporal.cl | [lyx-2] occupies-temporal-region has domain process or process-boundary  and range temporal-region | `ax_lyx_2` | full |  |
| common-logic/spatiotemporal.cl | [geq-1] Spatiotemporal regions always project on to some spatial region at any time | `ax_geq_1` | full |  |
| common-logic/spatiotemporal.cl | [mdb-1] Every spatial region is a projection from a spatiotemporal region | `ax_mdb_1` | full |  |
| common-logic/spatiotemporal.cl | [vvo-1] occupies-spatiotemporal-region has domain process or process-boundary  and range spatiotemporal-region | `ax_vvo_1` | full |  |
| common-logic/spatiotemporal.cl | [fzy-1] A process occupies at least a temporal interval | `ax_fzy_1` | full |  |
| common-logic/spatiotemporal.cl | [jiv-1] If one occurrent is part of another, then the temporal region of the first is part of the temporal region of the second | `ax_jiv_1` | full |  |
| common-logic/spatiotemporal.cl | [iqe-1] If one process or process boundary is part of another, then their corresponding temporal regions are also in a parthood relation | `ax_iqe_1` | full |  |
| common-logic/spatiotemporal.cl | [kqv-2] If a process or process boundary is part of another, their spatiotemporal regions are part too | `ax_kqv_2` | full |  |
| common-logic/spatiotemporal.cl | [tao-1] process or process-boundary p occupies-temporal-region t iff every part of p temporally occupies a part of t, and there isn't a smaller part of t that p occupies. | `ax_tao_1` | full |  |
| common-logic/spatiotemporal.cl | [dki-1] process p (or boundary) occupies-spatiotemporal-region st iff every part of p  occupies-spatiotemporal-region a part of st, and there isn't a smaller part of st that p occupies. | `ax_dki_1` | full |  |
| common-logic/material-entity.cl | [jrm-1] member-part-of and has-member-part are inverse relations | `ax_jrm_1` | full |  |
| common-logic/material-entity.cl | [yip-1] member-part-of is dissective on third argument, a temporal region | `ax_yip_1` | full |  |
| common-logic/material-entity.cl | [uhs-1] An object aggregate always has at least one member | `ax_uhs_1` | full |  |
| common-logic/material-entity.cl | [dvq-1] member-part-of is time indexed and has domain: object and range: object-aggregate | `ax_dvq_1` | full |  |
| common-logic/material-entity.cl | [yir-1] A fiat object part =def a proper part of an object | `ax_yir_1` | full |  |
| common-logic/material-entity.cl | [udu-1] i is an immaterial entity = Def. i is an independent continuant that has no material entities as parts. | `ax_udu_1` | full |  |
| common-logic/material-entity.cl | [ilw-1] Any continuant that doesn't s-depend or g-depend on something is an independant continuant | `ax_ilw_1` | full |  |
| common-logic/material-entity.cl | [ibd-1] An object aggregate has more than one member at at least one time | `ax_ibd_1` | full |  |
| common-logic/material-entity.cl | [fsy-1] all parts of an aggregate overlap some member | `ax_fsy_1` | full |  |
| common-logic/material-entity.cl | [evk-1] An object aggregate has member parts only disjoint objects | `ax_evk_1` | full |  |
| common-logic/specific-dependency.cl | [dzz-1] inheres-in and bearer-of are inverse relations | `ax_dzz_1` | full |  |
| common-logic/specific-dependency.cl | [pvk-1] realizes and has-realization are inverse relations | `ax_pvk_1` | full |  |
| common-logic/specific-dependency.cl | [tla-1] has-material-basis and material-basis-of are inverse relations | `ax_tla_1` | full |  |
| common-logic/specific-dependency.cl | [yct-1] specifically-depends-on and specifically-depended-on-by are inverse relations | `ax_yct_1` | full |  |
| common-logic/specific-dependency.cl | [grx-1] When a realizable entity is realized, the bearer of the thing realized participates in the realization process | `ax_grx_1` | full |  |
| common-logic/specific-dependency.cl | [hnl-1] has-material-basis is dissective on third argument, a temporal region | `ax_hnl_1` | full |  |
| common-logic/specific-dependency.cl | [oot-1] realizes has domain process and range realizable-entity | `ax_oot_1` | full |  |
| common-logic/specific-dependency.cl | [bks-2] No role changes type during its existence | `ax_bks_2` | full |  |
| common-logic/specific-dependency.cl | [myu-1] specifically-depends-on is transitive | `ax_myu_1` | full |  |
| common-logic/specific-dependency.cl | [nfe-1] if s s-depends_on c then s and c never share common parts (s,c continuants) | `ax_nfe_1` | full |  |
| common-logic/specific-dependency.cl | [vhg-1] A realizable entity exists at least at the beginning of the realization process | `ax_vhg_1` | full |  |
| common-logic/specific-dependency.cl | [cfs-1] has-material-basis is time indexed and has domain: disposition and range: material-entity | `ax_cfs_1` | full |  |
| common-logic/specific-dependency.cl | [iyu-1] If s s-depends-on c then there's at least one time when they both exist and whenever s exists, c must also exist | `ax_iyu_1` | full |  |
| common-logic/specific-dependency.cl | [dbp-4] b is a relational quality =Def. b is a quality and there exists c and d such that b and c are not identical, & b specifically depends on on c & b specifically depends on d | `ax_dbp_4` | full |  |
| common-logic/specific-dependency.cl | [tht-1] a inheres_in b =Def. a is a specifically dependent continuant and b is an independent continuant that is not a spatial region and a s-depends_on b. | `ax_tht_1` | full |  |
| common-logic/specific-dependency.cl | [akq-1] Definition of specifically dependent continuant. | `ax_akq_1` | full |  |
| common-logic/specific-dependency.cl | [uxo-1] The material basis of a disposition is part of the bearer of the disposition | `ax_uxo_1` | full |  |
| common-logic/specific-dependency.cl | [kkl-1] specifically-depends-on has domain specifically-dependent-continuant and range specifically-dependent-continuant or independent-continuant but not spatial-region | `ax_kkl_1` | full |  |
| common-logic/specific-dependency.cl | [cgn-1] At every time a specific dependent s participates in a process p there's a part of that time, during which there's an independent-continuant that s s-depends on, and that participates in p at that time | `ax_cgn_1` | full | also stated in `participation.cl` (identical formula, checked by the generator) |
| common-logic/generic-dependence.cl | [zba-1] concretizes and is-concretized-by are inverse relations | `ax_zba_1` | full |  |
| common-logic/generic-dependence.cl | [mvp-1] generically-depends-on and is-carrier-of are inverse relations | `ax_mvp_1` | full |  |
| common-logic/generic-dependence.cl | [nyz-1] concretizes is dissective on third argument, a temporal region | `ax_nyz_1` | full |  |
| common-logic/generic-dependence.cl | [ibk-1] Along with qaf-1 this axiom has the consequence that a generically dependent continuant must always be concretized by something | `ax_ibk_1` | full |  |
| common-logic/generic-dependence.cl | [otx-1] a g-dependent continuant b g-depends on an independent continuant c at t means: there inheres in c at t an s-dependent continuant which concretizes b at t | `ax_otx_1` | full |  |
| common-logic/generic-dependence.cl | [rog-1] concretizes is time indexed and has domain: specifically-dependent-continuant or process  and range: generically-dependent-continuant | `ax_rog_1` | full |  |
| common-logic/generic-dependence.cl | [ekp-1] generically-depends-on is time indexed and has domain: generically-dependent-continuant and range: independent-continuant but not spatial-region | `ax_ekp_1` | full |  |
| common-logic/generic-dependence.cl | [cik-1] If a specifically-dependent-continuant concretizes a gdc then the gdc generically-depends-on the bearer of the sdc | `ax_cik_1` | full |  |
| common-logic/generic-dependence.cl | [fmm-1] If a generically dependent continuant participates in a process p then, if it is concretized as a process, that process is part of p, and if concretized as an sdc then the bearer of that sdc participates in the process | `ax_fmm_1` | full | also stated in `participation.cl` (identical formula, checked by the generator) |
| common-logic/participation.cl | [xjr-1] participates-in and has-participant are inverse relations | `ax_xjr_1` | full |  |
| common-logic/participation.cl | [trl-1] At every time a process exists it has a participant | `ax_trl_1` | full |  |
| common-logic/participation.cl | [yjm-1] participates-in is dissective on third argument, a temporal region | `ax_yjm_1` | full |  |
| common-logic/participation.cl | [kxe-1] If c participates in p at t and p occupies-temporal-region r then t is part of r | `ax_kxe_1` | full |  |
| common-logic/participation.cl | [ild-2] participates-in is time indexed and has domain: independent-continuant or specifically-dependent-continuant or generically-dependent-continuant  but not spatial-region and range: process | `ax_ild_2` | full |  |
| common-logic/history.cl | [abx-1] history-of and has-history are inverse relations | `ax_abx_1` | full |  |
| common-logic/history.cl | [zek-1] history-of is functional on second argument | `ax_zek_1` | full |  |
| common-logic/history.cl | [woe-1] history-of is functional on first argument | `ax_woe_1` | full |  |
| common-logic/history.cl | [vvy-1] every history is the history of something | `ax_vvy_1` | full |  |
| common-logic/history.cl | [okt-1] every material-entity has a history | `ax_okt_1` | full |  |
| common-logic/history.cl | [lga-1] a material entity participates in its history | `ax_lga_1` | full |  |
| common-logic/history.cl | [uzz-1] material entity and its history exist at exactly the same times | `ax_uzz_1` | full |  |
| common-logic/history.cl | [rph-1] history-of has domain history and range material-entity | `ax_rph_1` | full |  |
| common-logic/temporalized-relations.cl | [asd-1] located-in at some time | `ax_asd_1` | full |  |
| common-logic/temporalized-relations.cl | [gkc-1] concretizes at some time | `ax_gkc_1` | full |  |
| common-logic/temporalized-relations.cl | [spm-1] location-of at some time | `ax_spm_1` | full |  |
| common-logic/temporalized-relations.cl | [qkm-1] is-carrier-of at some time | `ax_qkm_1` | full |  |
| common-logic/temporalized-relations.cl | [kax-1] member-part-of at some time | `ax_kax_1` | full |  |
| common-logic/temporalized-relations.cl | [smy-1] has-member-part at some time | `ax_smy_1` | full |  |
| common-logic/temporalized-relations.cl | [ebs-1] has-participant at some time | `ax_ebs_1` | full |  |
| common-logic/temporalized-relations.cl | [oia-1] participates-in at some time | `ax_oia_1` | full |  |
| common-logic/temporalized-relations.cl | [fyy-1] rdf:type is interpreted as meaning an instance is a given type whenever it exists, and that the instance exists at some point. | `ax_fyy_1` | full |  |
| common-logic/temporalized-relations.cl | [zgk-1] is-concretized-by at some time | `ax_zgk_1` | full |  |
| common-logic/temporalized-relations.cl | [exa-1] material-basis-of at some time | `ax_exa_1` | full |  |
| common-logic/temporalized-relations.cl | [lzq-1] continuant-part-of at some time | `ax_lzq_1` | full |  |
| common-logic/temporalized-relations.cl | [fqc-1] has-material-basis at some time | `ax_fqc_1` | full |  |
| common-logic/temporalized-relations.cl | [jvz-1] has-continuant-part at some time | `ax_jvz_1` | full |  |
| common-logic/temporalized-relations.cl | [vrq-1] generically-depends-on at some time | `ax_vrq_1` | full |  |
| common-logic/temporalized-relations.cl | [yci-1] occupies-spatial-region at some time | `ax_yci_1` | full |  |
| common-logic/temporalized-relations.cl | [epa-1] spatially-projects-onto at some time | `ax_epa_1` | full |  |
| common-logic/temporalized-relations.cl | [sql-1] proper-continuant-part-of at some time | `ax_sql_1` | full |  |
| common-logic/temporalized-relations.cl | [ule-1] has-proper-continuant-part at some time | `ax_ule_1` | full |  |
| common-logic/temporalized-relations.cl | [vdo-1] located-in at all times | `ax_vdo_1` | full |  |
| common-logic/temporalized-relations.cl | [uge-1] concretizes at all times | `ax_uge_1` | full |  |
| common-logic/temporalized-relations.cl | [imi-1] location-of at all times | `ax_imi_1` | full |  |
| common-logic/temporalized-relations.cl | [fya-1] is-carrier-of at all times | `ax_fya_1` | full |  |
| common-logic/temporalized-relations.cl | [maf-1] member-part-of at all times | `ax_maf_1` | full |  |
| common-logic/temporalized-relations.cl | [xwi-1] has-member-part at all times | `ax_xwi_1` | full |  |
| common-logic/temporalized-relations.cl | [wyo-1] has-participant at all times | `ax_wyo_1` | full |  |
| common-logic/temporalized-relations.cl | [ghl-1] participates-in at all times | `ax_ghl_1` | full |  |
| common-logic/temporalized-relations.cl | [qhq-1] is-concretized-by at all times | `ax_qhq_1` | full |  |
| common-logic/temporalized-relations.cl | [scx-1] material-basis-of at all times | `ax_scx_1` | full |  |
| common-logic/temporalized-relations.cl | [ztt-1] continuant-part-of at all times | `ax_ztt_1` | full |  |
| common-logic/temporalized-relations.cl | [qdl-1] has-material-basis at all times | `ax_qdl_1` | full |  |
| common-logic/temporalized-relations.cl | [uhy-1] has-continuant-part at all times | `ax_uhy_1` | full |  |
| common-logic/temporalized-relations.cl | [wie-1] generically-depends-on at all times | `ax_wie_1` | full |  |
| common-logic/temporalized-relations.cl | [tpr-1] occupies-spatial-region at all times | `ax_tpr_1` | full |  |
| common-logic/temporalized-relations.cl | [ogh-1] spatially-projects-onto at all times | `ax_ogh_1` | full |  |
| common-logic/temporalized-relations.cl | [jiz-1] proper-continuant-part-of at all times | `ax_jiz_1` | full |  |
| common-logic/temporalized-relations.cl | [mxe-1] has-proper-continuant-part at all times | `ax_mxe_1` | full |  |
| owl/bfo-core.ofn | Ontology header, IRIs, prefixes | - | informative | No logical content (ontology IRI, prefixes). |
| owl/bfo-core.ofn | Class declaration BFO_0000001 (entity) | `OClass.entity` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000002 (continuant) | `OClass.continuant` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000003 (occurrent) | `OClass.occurrent` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000004 (independent continuant) | `OClass.independentContinuant` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000006 (spatial region) | `OClass.spatialRegion` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000008 (temporal region) | `OClass.temporalRegion` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000009 (two-dimensional spatial region) | `OClass.twoDimensionalSpatialRegion` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000011 (spatiotemporal region) | `OClass.spatiotemporalRegion` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000015 (process) | `OClass.process` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000016 (disposition) | `OClass.disposition` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000017 (realizable entity) | `OClass.realizableEntity` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000018 (zero-dimensional spatial region) | `OClass.zeroDimensionalSpatialRegion` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000019 (quality) | `OClass.quality` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000020 (specifically dependent continuant) | `OClass.specificallyDependentContinuant` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000023 (role) | `OClass.role` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000024 (fiat object part) | `OClass.fiatObjectPart` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000026 (one-dimensional spatial region) | `OClass.oneDimensionalSpatialRegion` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000027 (object aggregate) | `OClass.objectAggregate` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000028 (three-dimensional spatial region) | `OClass.threeDimensionalSpatialRegion` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000029 (site) | `OClass.site` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000030 (object) | `OClass.object` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000031 (generically dependent continuant) | `OClass.genericallyDependentContinuant` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000034 (function) | `OClass.function` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000035 (process boundary) | `OClass.processBoundary` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000038 (one-dimensional temporal region) | `OClass.oneDimensionalTemporalRegion` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000040 (material entity) | `OClass.materialEntity` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000140 (continuant fiat boundary) | `OClass.continuantFiatBoundary` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000141 (immaterial entity) | `OClass.immaterialEntity` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000142 (fiat line) | `OClass.fiatLine` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000145 (relational quality) | `OClass.relationalQuality` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000146 (fiat surface) | `OClass.fiatSurface` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000147 (fiat point) | `OClass.fiatPoint` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000148 (zero-dimensional temporal region) | `OClass.zeroDimensionalTemporalRegion` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000182 (history) | `OClass.history` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000202 (temporal interval) | `OClass.temporalInterval` | full |  |
| owl/bfo-core.ofn | Class declaration BFO_0000203 (temporal instant) | `OClass.temporalInstant` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000054 (has realization) | `OProp.hasRealization` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000055 (realizes) | `OProp.realizes` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000056 (participates in) | `OProp.participatesIn` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000057 (has participant) | `OProp.hasParticipant` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000058 (is concretized by) | `OProp.isConcretizedBy` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000059 (concretizes) | `OProp.concretizes` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000062 (preceded by) | `OProp.precededBy` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000063 (precedes) | `OProp.precedes` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000066 (occurs in) | `OProp.occursIn` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000084 (generically depends on) | `OProp.genericallyDependsOn` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000101 (is carrier of) | `OProp.isCarrierOf` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000108 (exists at) | `OProp.existsAt` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000115 (has member part) | `OProp.hasMemberPart` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000117 (has occurrent part) | `OProp.hasOccurrentPart` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000121 (has temporal part) | `OProp.hasTemporalPart` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000124 (location of) | `OProp.locationOf` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000127 (material basis of) | `OProp.materialBasisOf` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000129 (member part of) | `OProp.memberPartOf` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000132 (occurrent part of) | `OProp.occurrentPartOf` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000139 (temporal part of) | `OProp.temporalPartOf` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000153 (temporally projects onto) | `OProp.temporallyProjectsOnto` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000171 (located in) | `OProp.locatedIn` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000176 (continuant part of) | `OProp.continuantPartOf` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000178 (has continuant part) | `OProp.hasContinuantPart` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000183 (environs) | `OProp.environs` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000184 (history of) | `OProp.historyOf` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000185 (has history) | `OProp.hasHistory` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000194 (specifically depended on by) | `OProp.specificallyDependedOnBy` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000195 (specifically depends on) | `OProp.specificallyDependsOn` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000196 (bearer of) | `OProp.bearerOf` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000197 (inheres in) | `OProp.inheresIn` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000199 (occupies temporal region) | `OProp.occupiesTemporalRegion` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000200 (occupies spatiotemporal region) | `OProp.occupiesSpatiotemporalRegion` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000210 (occupies spatial region) | `OProp.occupiesSpatialRegion` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000216 (spatially projects onto) | `OProp.spatiallyProjectsOnto` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000218 (has material basis) | `OProp.hasMaterialBasis` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000221 (first instant of) | `OProp.firstInstantOf` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000222 (has first instant) | `OProp.hasFirstInstant` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000223 (last instant of) | `OProp.lastInstantOf` | full |  |
| owl/bfo-core.ofn | ObjectProperty declaration BFO_0000224 (has last instant) | `OProp.hasLastInstant` | full |  |
| owl/bfo-core.ofn | Annotation assertions (labels, definitions, elucidations, examples, scope notes; 11 annotation properties) | - | informative | Natural-language annotations; they state no logical requirement. |
| OWL 2 Direct Semantics (constructors used) | Union, intersection, complement, universal restriction; the nine axiom kinds | `CE.sem`, `OAxiom.sat`, `OInterp.models` | full | restricted to the constructors in the file |
| owl/bfo-core.ofn | #0 InverseObjectProperties(has_realization realizes) | `bfoCoreAxioms` entry 0 | full | entailed by the first-order theory: `owl_0` |
| owl/bfo-core.ofn | #1 ObjectPropertyDomain(has_realization realizable_entity) | `bfoCoreAxioms` entry 1 | full | entailed by the first-order theory: `owl_1` |
| owl/bfo-core.ofn | #2 ObjectPropertyRange(has_realization process) | `bfoCoreAxioms` entry 2 | full | entailed by the first-order theory: `owl_2` |
| owl/bfo-core.ofn | #3 ObjectPropertyDomain(realizes process) | `bfoCoreAxioms` entry 3 | full | entailed by the first-order theory: `owl_3` |
| owl/bfo-core.ofn | #4 ObjectPropertyRange(realizes realizable_entity) | `bfoCoreAxioms` entry 4 | full | entailed by the first-order theory: `owl_4` |
| owl/bfo-core.ofn | #5 InverseObjectProperties(participates_in has_participant) | `bfoCoreAxioms` entry 5 | full | entailed by the first-order theory: `owl_5` |
| owl/bfo-core.ofn | #6 ObjectPropertyDomain(participates_in ObjectUnionOf(specifically_dependent_continuant generically_dependent_continuant ObjectIntersectionOf(independent_continuant ObjectComplementOf(spatial_region)))) | `bfoCoreAxioms` entry 6 | full | entailed by the first-order theory: `owl_6` |
| owl/bfo-core.ofn | #7 ObjectPropertyRange(participates_in process) | `bfoCoreAxioms` entry 7 | full | entailed by the first-order theory: `owl_7` |
| owl/bfo-core.ofn | #8 ObjectPropertyDomain(has_participant process) | `bfoCoreAxioms` entry 8 | full | entailed by the first-order theory: `owl_8` |
| owl/bfo-core.ofn | #9 ObjectPropertyRange(has_participant ObjectUnionOf(specifically_dependent_continuant generically_dependent_continuant ObjectIntersectionOf(independent_continuant ObjectComplementOf(spatial_region)))) | `bfoCoreAxioms` entry 9 | full | entailed by the first-order theory: `owl_9` |
| owl/bfo-core.ofn | #10 InverseObjectProperties(is_concretized_by concretizes) | `bfoCoreAxioms` entry 10 | full | entailed by the first-order theory: `owl_10` |
| owl/bfo-core.ofn | #11 ObjectPropertyDomain(is_concretized_by generically_dependent_continuant) | `bfoCoreAxioms` entry 11 | full | entailed by the first-order theory: `owl_11` |
| owl/bfo-core.ofn | #12 ObjectPropertyRange(is_concretized_by ObjectUnionOf(process specifically_dependent_continuant)) | `bfoCoreAxioms` entry 12 | full | entailed by the first-order theory: `owl_12` |
| owl/bfo-core.ofn | #13 ObjectPropertyDomain(concretizes ObjectUnionOf(process specifically_dependent_continuant)) | `bfoCoreAxioms` entry 13 | full | entailed by the first-order theory: `owl_13` |
| owl/bfo-core.ofn | #14 ObjectPropertyRange(concretizes generically_dependent_continuant) | `bfoCoreAxioms` entry 14 | full | entailed by the first-order theory: `owl_14` |
| owl/bfo-core.ofn | #15 InverseObjectProperties(preceded_by precedes) | `bfoCoreAxioms` entry 15 | full | entailed by the first-order theory: `owl_15` |
| owl/bfo-core.ofn | #16 TransitiveObjectProperty(preceded_by) | `bfoCoreAxioms` entry 16 | full | entailed by the first-order theory: `owl_16` |
| owl/bfo-core.ofn | #17 ObjectPropertyDomain(preceded_by occurrent) | `bfoCoreAxioms` entry 17 | full | entailed by the first-order theory: `owl_17` |
| owl/bfo-core.ofn | #18 ObjectPropertyRange(preceded_by occurrent) | `bfoCoreAxioms` entry 18 | full | entailed by the first-order theory: `owl_18` |
| owl/bfo-core.ofn | #19 TransitiveObjectProperty(precedes) | `bfoCoreAxioms` entry 19 | full | entailed by the first-order theory: `owl_19` |
| owl/bfo-core.ofn | #20 ObjectPropertyDomain(precedes occurrent) | `bfoCoreAxioms` entry 20 | full | entailed by the first-order theory: `owl_20` |
| owl/bfo-core.ofn | #21 ObjectPropertyRange(precedes occurrent) | `bfoCoreAxioms` entry 21 | full | entailed by the first-order theory: `owl_21` |
| owl/bfo-core.ofn | #22 InverseObjectProperties(occurs_in environs) | `bfoCoreAxioms` entry 22 | full | entailed by the first-order theory: `owl_22` |
| owl/bfo-core.ofn | #23 ObjectPropertyDomain(occurs_in ObjectUnionOf(process process_boundary)) | `bfoCoreAxioms` entry 23 | full | entailed by the first-order theory: `owl_23` |
| owl/bfo-core.ofn | #24 ObjectPropertyRange(occurs_in ObjectUnionOf(site material_entity)) | `bfoCoreAxioms` entry 24 | full | entailed by the first-order theory: `owl_24` |
| owl/bfo-core.ofn | #25 InverseObjectProperties(generically_depends_on is_carrier_of) | `bfoCoreAxioms` entry 25 | full | entailed by the first-order theory: `owl_25` |
| owl/bfo-core.ofn | #26 ObjectPropertyDomain(generically_depends_on generically_dependent_continuant) | `bfoCoreAxioms` entry 26 | full | entailed by the first-order theory: `owl_26` |
| owl/bfo-core.ofn | #27 ObjectPropertyRange(generically_depends_on ObjectIntersectionOf(independent_continuant ObjectComplementOf(spatial_region))) | `bfoCoreAxioms` entry 27 | full | entailed by the first-order theory: `owl_27` |
| owl/bfo-core.ofn | #28 ObjectPropertyDomain(is_carrier_of ObjectIntersectionOf(independent_continuant ObjectComplementOf(spatial_region))) | `bfoCoreAxioms` entry 28 | full | entailed by the first-order theory: `owl_28` |
| owl/bfo-core.ofn | #29 ObjectPropertyRange(is_carrier_of generically_dependent_continuant) | `bfoCoreAxioms` entry 29 | full | entailed by the first-order theory: `owl_29` |
| owl/bfo-core.ofn | #30 ObjectPropertyDomain(exists_at entity) | `bfoCoreAxioms` entry 30 | full | entailment not proved (Observation 3) |
| owl/bfo-core.ofn | #31 ObjectPropertyRange(exists_at temporal_region) | `bfoCoreAxioms` entry 31 | full | entailed by the first-order theory: `owl_31` |
| owl/bfo-core.ofn | #32 SubObjectPropertyOf(has_member_part has_continuant_part) | `bfoCoreAxioms` entry 32 | full | entailed by the first-order theory: `owl_32` |
| owl/bfo-core.ofn | #33 InverseObjectProperties(has_member_part member_part_of) | `bfoCoreAxioms` entry 33 | full | entailed by the first-order theory: `owl_33` |
| owl/bfo-core.ofn | #34 ObjectPropertyDomain(has_member_part material_entity) | `bfoCoreAxioms` entry 34 | full | entailed by the first-order theory: `owl_34` |
| owl/bfo-core.ofn | #35 ObjectPropertyRange(has_member_part material_entity) | `bfoCoreAxioms` entry 35 | full | entailed by the first-order theory: `owl_35` |
| owl/bfo-core.ofn | #36 InverseObjectProperties(has_occurrent_part occurrent_part_of) | `bfoCoreAxioms` entry 36 | full | entailed by the first-order theory: `owl_36` |
| owl/bfo-core.ofn | #37 TransitiveObjectProperty(has_occurrent_part) | `bfoCoreAxioms` entry 37 | full | entailed by the first-order theory: `owl_37` |
| owl/bfo-core.ofn | #38 ObjectPropertyDomain(has_occurrent_part occurrent) | `bfoCoreAxioms` entry 38 | full | entailed by the first-order theory: `owl_38` |
| owl/bfo-core.ofn | #39 ObjectPropertyRange(has_occurrent_part occurrent) | `bfoCoreAxioms` entry 39 | full | entailed by the first-order theory: `owl_39` |
| owl/bfo-core.ofn | #40 SubObjectPropertyOf(has_temporal_part has_occurrent_part) | `bfoCoreAxioms` entry 40 | full | entailed by the first-order theory: `owl_40` |
| owl/bfo-core.ofn | #41 InverseObjectProperties(has_temporal_part temporal_part_of) | `bfoCoreAxioms` entry 41 | full | entailed by the first-order theory: `owl_41` |
| owl/bfo-core.ofn | #42 TransitiveObjectProperty(has_temporal_part) | `bfoCoreAxioms` entry 42 | full | entailed by the first-order theory: `owl_42` |
| owl/bfo-core.ofn | #43 ObjectPropertyDomain(has_temporal_part occurrent) | `bfoCoreAxioms` entry 43 | full | entailed by the first-order theory: `owl_43` |
| owl/bfo-core.ofn | #44 ObjectPropertyRange(has_temporal_part occurrent) | `bfoCoreAxioms` entry 44 | full | entailed by the first-order theory: `owl_44` |
| owl/bfo-core.ofn | #45 InverseObjectProperties(location_of located_in) | `bfoCoreAxioms` entry 45 | full | entailed by the first-order theory: `owl_45` |
| owl/bfo-core.ofn | #46 ObjectPropertyDomain(location_of ObjectIntersectionOf(independent_continuant ObjectComplementOf(spatial_region))) | `bfoCoreAxioms` entry 46 | full | entailed by the first-order theory: `owl_46` |
| owl/bfo-core.ofn | #47 ObjectPropertyRange(location_of ObjectIntersectionOf(independent_continuant ObjectComplementOf(spatial_region))) | `bfoCoreAxioms` entry 47 | full | entailed by the first-order theory: `owl_47` |
| owl/bfo-core.ofn | #48 InverseObjectProperties(material_basis_of has_material_basis) | `bfoCoreAxioms` entry 48 | full | entailed by the first-order theory: `owl_48` |
| owl/bfo-core.ofn | #49 ObjectPropertyDomain(material_basis_of material_entity) | `bfoCoreAxioms` entry 49 | full | entailed by the first-order theory: `owl_49` |
| owl/bfo-core.ofn | #50 ObjectPropertyRange(material_basis_of disposition) | `bfoCoreAxioms` entry 50 | full | entailed by the first-order theory: `owl_50` |
| owl/bfo-core.ofn | #51 SubObjectPropertyOf(member_part_of continuant_part_of) | `bfoCoreAxioms` entry 51 | full | entailed by the first-order theory: `owl_51` |
| owl/bfo-core.ofn | #52 ObjectPropertyDomain(member_part_of material_entity) | `bfoCoreAxioms` entry 52 | full | entailed by the first-order theory: `owl_52` |
| owl/bfo-core.ofn | #53 ObjectPropertyRange(member_part_of material_entity) | `bfoCoreAxioms` entry 53 | full | entailed by the first-order theory: `owl_53` |
| owl/bfo-core.ofn | #54 TransitiveObjectProperty(occurrent_part_of) | `bfoCoreAxioms` entry 54 | full | entailed by the first-order theory: `owl_54` |
| owl/bfo-core.ofn | #55 ObjectPropertyDomain(occurrent_part_of occurrent) | `bfoCoreAxioms` entry 55 | full | entailed by the first-order theory: `owl_55` |
| owl/bfo-core.ofn | #56 ObjectPropertyRange(occurrent_part_of occurrent) | `bfoCoreAxioms` entry 56 | full | entailed by the first-order theory: `owl_56` |
| owl/bfo-core.ofn | #57 SubObjectPropertyOf(temporal_part_of occurrent_part_of) | `bfoCoreAxioms` entry 57 | full | entailed by the first-order theory: `owl_57` |
| owl/bfo-core.ofn | #58 TransitiveObjectProperty(temporal_part_of) | `bfoCoreAxioms` entry 58 | full | entailed by the first-order theory: `owl_58` |
| owl/bfo-core.ofn | #59 ObjectPropertyDomain(temporal_part_of occurrent) | `bfoCoreAxioms` entry 59 | full | entailed by the first-order theory: `owl_59` |
| owl/bfo-core.ofn | #60 ObjectPropertyRange(temporal_part_of occurrent) | `bfoCoreAxioms` entry 60 | full | entailed by the first-order theory: `owl_60` |
| owl/bfo-core.ofn | #61 FunctionalObjectProperty(temporally_projects_onto) | `bfoCoreAxioms` entry 61 | full | entailed by the first-order theory: `owl_61` |
| owl/bfo-core.ofn | #62 ObjectPropertyDomain(temporally_projects_onto spatiotemporal_region) | `bfoCoreAxioms` entry 62 | full | entailed by the first-order theory: `owl_62` |
| owl/bfo-core.ofn | #63 ObjectPropertyRange(temporally_projects_onto temporal_region) | `bfoCoreAxioms` entry 63 | full | entailed by the first-order theory: `owl_63` |
| owl/bfo-core.ofn | #64 ObjectPropertyDomain(located_in ObjectIntersectionOf(independent_continuant ObjectComplementOf(spatial_region))) | `bfoCoreAxioms` entry 64 | full | entailed by the first-order theory: `owl_64` |
| owl/bfo-core.ofn | #65 ObjectPropertyRange(located_in ObjectIntersectionOf(independent_continuant ObjectComplementOf(spatial_region))) | `bfoCoreAxioms` entry 65 | full | entailed by the first-order theory: `owl_65` |
| owl/bfo-core.ofn | #66 InverseObjectProperties(continuant_part_of has_continuant_part) | `bfoCoreAxioms` entry 66 | full | entailed by the first-order theory: `owl_66` |
| owl/bfo-core.ofn | #67 ObjectPropertyDomain(continuant_part_of continuant) | `bfoCoreAxioms` entry 67 | full | entailed by the first-order theory: `owl_67` |
| owl/bfo-core.ofn | #68 ObjectPropertyRange(continuant_part_of continuant) | `bfoCoreAxioms` entry 68 | full | entailed by the first-order theory: `owl_68` |
| owl/bfo-core.ofn | #69 ObjectPropertyDomain(has_continuant_part continuant) | `bfoCoreAxioms` entry 69 | full | entailed by the first-order theory: `owl_69` |
| owl/bfo-core.ofn | #70 ObjectPropertyRange(has_continuant_part continuant) | `bfoCoreAxioms` entry 70 | full | entailed by the first-order theory: `owl_70` |
| owl/bfo-core.ofn | #71 ObjectPropertyDomain(environs ObjectUnionOf(site material_entity)) | `bfoCoreAxioms` entry 71 | full | entailed by the first-order theory: `owl_71` |
| owl/bfo-core.ofn | #72 ObjectPropertyRange(environs ObjectUnionOf(process process_boundary)) | `bfoCoreAxioms` entry 72 | full | entailed by the first-order theory: `owl_72` |
| owl/bfo-core.ofn | #73 InverseObjectProperties(history_of has_history) | `bfoCoreAxioms` entry 73 | full | entailed by the first-order theory: `owl_73` |
| owl/bfo-core.ofn | #74 FunctionalObjectProperty(history_of) | `bfoCoreAxioms` entry 74 | full | entailed by the first-order theory: `owl_74` |
| owl/bfo-core.ofn | #75 InverseFunctionalObjectProperty(history_of) | `bfoCoreAxioms` entry 75 | full | entailed by the first-order theory: `owl_75` |
| owl/bfo-core.ofn | #76 ObjectPropertyDomain(history_of history) | `bfoCoreAxioms` entry 76 | full | entailed by the first-order theory: `owl_76` |
| owl/bfo-core.ofn | #77 ObjectPropertyRange(history_of material_entity) | `bfoCoreAxioms` entry 77 | full | entailed by the first-order theory: `owl_77` |
| owl/bfo-core.ofn | #78 ObjectPropertyDomain(has_history material_entity) | `bfoCoreAxioms` entry 78 | full | entailed by the first-order theory: `owl_78` |
| owl/bfo-core.ofn | #79 ObjectPropertyRange(has_history history) | `bfoCoreAxioms` entry 79 | full | entailed by the first-order theory: `owl_79` |
| owl/bfo-core.ofn | #80 InverseObjectProperties(specifically_depended_on_by specifically_depends_on) | `bfoCoreAxioms` entry 80 | full | entailed by the first-order theory: `owl_80` |
| owl/bfo-core.ofn | #81 ObjectPropertyDomain(specifically_depended_on_by ObjectUnionOf(specifically_dependent_continuant ObjectIntersectionOf(independent_continuant ObjectComplementOf(spatial_region)))) | `bfoCoreAxioms` entry 81 | full | entailed by the first-order theory: `owl_81` |
| owl/bfo-core.ofn | #82 ObjectPropertyRange(specifically_depended_on_by specifically_dependent_continuant) | `bfoCoreAxioms` entry 82 | full | entailed by the first-order theory: `owl_82` |
| owl/bfo-core.ofn | #83 ObjectPropertyDomain(specifically_depends_on specifically_dependent_continuant) | `bfoCoreAxioms` entry 83 | full | entailed by the first-order theory: `owl_83` |
| owl/bfo-core.ofn | #84 ObjectPropertyRange(specifically_depends_on ObjectUnionOf(specifically_dependent_continuant ObjectIntersectionOf(independent_continuant ObjectComplementOf(spatial_region)))) | `bfoCoreAxioms` entry 84 | full | entailed by the first-order theory: `owl_84` |
| owl/bfo-core.ofn | #85 SubObjectPropertyOf(bearer_of specifically_depended_on_by) | `bfoCoreAxioms` entry 85 | full | entailed by the first-order theory: `owl_85` |
| owl/bfo-core.ofn | #86 InverseObjectProperties(bearer_of inheres_in) | `bfoCoreAxioms` entry 86 | full | entailed by the first-order theory: `owl_86` |
| owl/bfo-core.ofn | #87 ObjectPropertyDomain(bearer_of ObjectIntersectionOf(independent_continuant ObjectComplementOf(spatial_region))) | `bfoCoreAxioms` entry 87 | full | entailed by the first-order theory: `owl_87` |
| owl/bfo-core.ofn | #88 ObjectPropertyRange(bearer_of specifically_dependent_continuant) | `bfoCoreAxioms` entry 88 | full | entailed by the first-order theory: `owl_88` |
| owl/bfo-core.ofn | #89 SubObjectPropertyOf(inheres_in specifically_depends_on) | `bfoCoreAxioms` entry 89 | full | entailed by the first-order theory: `owl_89` |
| owl/bfo-core.ofn | #90 ObjectPropertyDomain(inheres_in specifically_dependent_continuant) | `bfoCoreAxioms` entry 90 | full | entailed by the first-order theory: `owl_90` |
| owl/bfo-core.ofn | #91 ObjectPropertyRange(inheres_in ObjectIntersectionOf(independent_continuant ObjectComplementOf(spatial_region))) | `bfoCoreAxioms` entry 91 | full | entailed by the first-order theory: `owl_91` |
| owl/bfo-core.ofn | #92 FunctionalObjectProperty(occupies_temporal_region) | `bfoCoreAxioms` entry 92 | full | entailed by the first-order theory: `owl_92` |
| owl/bfo-core.ofn | #93 ObjectPropertyDomain(occupies_temporal_region ObjectUnionOf(process process_boundary)) | `bfoCoreAxioms` entry 93 | full | entailed by the first-order theory: `owl_93` |
| owl/bfo-core.ofn | #94 ObjectPropertyRange(occupies_temporal_region temporal_region) | `bfoCoreAxioms` entry 94 | full | entailed by the first-order theory: `owl_94` |
| owl/bfo-core.ofn | #95 FunctionalObjectProperty(occupies_spatiotemporal_region) | `bfoCoreAxioms` entry 95 | full | entailed by the first-order theory: `owl_95` |
| owl/bfo-core.ofn | #96 ObjectPropertyDomain(occupies_spatiotemporal_region ObjectUnionOf(process process_boundary)) | `bfoCoreAxioms` entry 96 | full | entailed by the first-order theory: `owl_96` |
| owl/bfo-core.ofn | #97 ObjectPropertyRange(occupies_spatiotemporal_region spatiotemporal_region) | `bfoCoreAxioms` entry 97 | full | entailed by the first-order theory: `owl_97` |
| owl/bfo-core.ofn | #98 ObjectPropertyDomain(occupies_spatial_region ObjectIntersectionOf(independent_continuant ObjectComplementOf(spatial_region))) | `bfoCoreAxioms` entry 98 | full | entailed by the first-order theory: `owl_98` |
| owl/bfo-core.ofn | #99 ObjectPropertyRange(occupies_spatial_region spatial_region) | `bfoCoreAxioms` entry 99 | full | entailed by the first-order theory: `owl_99` |
| owl/bfo-core.ofn | #100 ObjectPropertyDomain(spatially_projects_onto spatiotemporal_region) | `bfoCoreAxioms` entry 100 | full | entailed by the first-order theory: `owl_100` |
| owl/bfo-core.ofn | #101 ObjectPropertyRange(spatially_projects_onto spatial_region) | `bfoCoreAxioms` entry 101 | full | entailed by the first-order theory: `owl_101` |
| owl/bfo-core.ofn | #102 ObjectPropertyDomain(has_material_basis disposition) | `bfoCoreAxioms` entry 102 | full | entailed by the first-order theory: `owl_102` |
| owl/bfo-core.ofn | #103 ObjectPropertyRange(has_material_basis material_entity) | `bfoCoreAxioms` entry 103 | full | entailed by the first-order theory: `owl_103` |
| owl/bfo-core.ofn | #104 InverseObjectProperties(first_instant_of has_first_instant) | `bfoCoreAxioms` entry 104 | full | entailed by the first-order theory: `owl_104` |
| owl/bfo-core.ofn | #105 ObjectPropertyDomain(first_instant_of temporal_instant) | `bfoCoreAxioms` entry 105 | full | entailed by the first-order theory: `owl_105` |
| owl/bfo-core.ofn | #106 ObjectPropertyRange(first_instant_of temporal_region) | `bfoCoreAxioms` entry 106 | full | entailed by the first-order theory: `owl_106` |
| owl/bfo-core.ofn | #107 FunctionalObjectProperty(has_first_instant) | `bfoCoreAxioms` entry 107 | full | entailed by the first-order theory: `owl_107` |
| owl/bfo-core.ofn | #108 ObjectPropertyDomain(has_first_instant temporal_region) | `bfoCoreAxioms` entry 108 | full | entailed by the first-order theory: `owl_108` |
| owl/bfo-core.ofn | #109 ObjectPropertyRange(has_first_instant temporal_instant) | `bfoCoreAxioms` entry 109 | full | entailed by the first-order theory: `owl_109` |
| owl/bfo-core.ofn | #110 InverseObjectProperties(last_instant_of has_last_instant) | `bfoCoreAxioms` entry 110 | full | entailed by the first-order theory: `owl_110` |
| owl/bfo-core.ofn | #111 ObjectPropertyDomain(last_instant_of temporal_instant) | `bfoCoreAxioms` entry 111 | full | entailed by the first-order theory: `owl_111` |
| owl/bfo-core.ofn | #112 ObjectPropertyRange(last_instant_of temporal_region) | `bfoCoreAxioms` entry 112 | full | entailed by the first-order theory: `owl_112` |
| owl/bfo-core.ofn | #113 FunctionalObjectProperty(has_last_instant) | `bfoCoreAxioms` entry 113 | full | entailed by the first-order theory: `owl_113` |
| owl/bfo-core.ofn | #114 ObjectPropertyDomain(has_last_instant temporal_region) | `bfoCoreAxioms` entry 114 | full | entailed by the first-order theory: `owl_114` |
| owl/bfo-core.ofn | #115 ObjectPropertyRange(has_last_instant temporal_instant) | `bfoCoreAxioms` entry 115 | full | entailed by the first-order theory: `owl_115` |
| owl/bfo-core.ofn | #116 SubClassOf(continuant entity) | `bfoCoreAxioms` entry 116 | full | entailed by the first-order theory: `owl_116` |
| owl/bfo-core.ofn | #117 SubClassOf(continuant ObjectAllValuesFrom(continuant_part_of continuant)) | `bfoCoreAxioms` entry 117 | full | entailed by the first-order theory: `owl_117` |
| owl/bfo-core.ofn | #118 DisjointClasses(continuant occurrent) | `bfoCoreAxioms` entry 118 | full | entailed by the first-order theory: `owl_118` |
| owl/bfo-core.ofn | #119 SubClassOf(occurrent entity) | `bfoCoreAxioms` entry 119 | full | entailed by the first-order theory: `owl_119` |
| owl/bfo-core.ofn | #120 SubClassOf(independent_continuant continuant) | `bfoCoreAxioms` entry 120 | full | entailed by the first-order theory: `owl_120` |
| owl/bfo-core.ofn | #121 SubClassOf(independent_continuant ObjectAllValuesFrom(continuant_part_of independent_continuant)) | `bfoCoreAxioms` entry 121 | full | entailed by the first-order theory: `owl_121` |
| owl/bfo-core.ofn | #122 SubClassOf(spatial_region immaterial_entity) | `bfoCoreAxioms` entry 122 | full | entailed by the first-order theory: `owl_122` |
| owl/bfo-core.ofn | #123 SubClassOf(spatial_region ObjectAllValuesFrom(continuant_part_of spatial_region)) | `bfoCoreAxioms` entry 123 | full | entailed by the first-order theory: `owl_123` |
| owl/bfo-core.ofn | #124 SubClassOf(temporal_region occurrent) | `bfoCoreAxioms` entry 124 | full | entailed by the first-order theory: `owl_124` |
| owl/bfo-core.ofn | #125 SubClassOf(temporal_region ObjectAllValuesFrom(occurrent_part_of temporal_region)) | `bfoCoreAxioms` entry 125 | full | entailed by the first-order theory: `owl_125` |
| owl/bfo-core.ofn | #126 SubClassOf(temporal_region ObjectAllValuesFrom(temporal_part_of temporal_region)) | `bfoCoreAxioms` entry 126 | full | entailed by the first-order theory: `owl_126` |
| owl/bfo-core.ofn | #127 SubClassOf(two-dimensional_spatial_region spatial_region) | `bfoCoreAxioms` entry 127 | full | entailed by the first-order theory: `owl_127` |
| owl/bfo-core.ofn | #128 SubClassOf(two-dimensional_spatial_region ObjectAllValuesFrom(has_continuant_part ObjectUnionOf(two-dimensional_spatial_region zero-dimensional_spatial_region one-dimensional_spatial_region))) | `bfoCoreAxioms` entry 128 | full | entailed by the first-order theory: `owl_128` |
| owl/bfo-core.ofn | #129 SubClassOf(spatiotemporal_region occurrent) | `bfoCoreAxioms` entry 129 | full | entailed by the first-order theory: `owl_129` |
| owl/bfo-core.ofn | #130 SubClassOf(spatiotemporal_region ObjectAllValuesFrom(occurrent_part_of spatiotemporal_region)) | `bfoCoreAxioms` entry 130 | full | entailed by the first-order theory: `owl_130` |
| owl/bfo-core.ofn | #131 SubClassOf(spatiotemporal_region ObjectAllValuesFrom(temporal_part_of spatiotemporal_region)) | `bfoCoreAxioms` entry 131 | full | entailed by the first-order theory: `owl_131` |
| owl/bfo-core.ofn | #132 SubClassOf(process occurrent) | `bfoCoreAxioms` entry 132 | full | entailed by the first-order theory: `owl_132` |
| owl/bfo-core.ofn | #133 SubClassOf(process ObjectAllValuesFrom(has_occurrent_part ObjectUnionOf(process process_boundary))) | `bfoCoreAxioms` entry 133 | full | entailed by the first-order theory: `owl_133` |
| owl/bfo-core.ofn | #134 SubClassOf(process ObjectAllValuesFrom(occurrent_part_of process)) | `bfoCoreAxioms` entry 134 | full | entailed by the first-order theory: `owl_134` |
| owl/bfo-core.ofn | #135 SubClassOf(process ObjectAllValuesFrom(temporal_part_of process)) | `bfoCoreAxioms` entry 135 | full | entailed by the first-order theory: `owl_135` |
| owl/bfo-core.ofn | #136 SubClassOf(disposition realizable_entity) | `bfoCoreAxioms` entry 136 | full | entailed by the first-order theory: `owl_136` |
| owl/bfo-core.ofn | #137 DisjointClasses(disposition role) | `bfoCoreAxioms` entry 137 | full | entailed by the first-order theory: `owl_137` |
| owl/bfo-core.ofn | #138 SubClassOf(realizable_entity specifically_dependent_continuant) | `bfoCoreAxioms` entry 138 | full | entailed by the first-order theory: `owl_138` |
| owl/bfo-core.ofn | #139 DisjointClasses(realizable_entity quality) | `bfoCoreAxioms` entry 139 | full | entailed by the first-order theory: `owl_139` |
| owl/bfo-core.ofn | #140 SubClassOf(zero-dimensional_spatial_region spatial_region) | `bfoCoreAxioms` entry 140 | full | entailed by the first-order theory: `owl_140` |
| owl/bfo-core.ofn | #141 SubClassOf(zero-dimensional_spatial_region ObjectAllValuesFrom(has_continuant_part zero-dimensional_spatial_region)) | `bfoCoreAxioms` entry 141 | full | entailed by the first-order theory: `owl_141` |
| owl/bfo-core.ofn | #142 SubClassOf(quality specifically_dependent_continuant) | `bfoCoreAxioms` entry 142 | full | entailed by the first-order theory: `owl_142` |
| owl/bfo-core.ofn | #143 SubClassOf(specifically_dependent_continuant continuant) | `bfoCoreAxioms` entry 143 | full | entailed by the first-order theory: `owl_143` |
| owl/bfo-core.ofn | #144 SubClassOf(role realizable_entity) | `bfoCoreAxioms` entry 144 | full | entailed by the first-order theory: `owl_144` |
| owl/bfo-core.ofn | #145 SubClassOf(fiat_object_part material_entity) | `bfoCoreAxioms` entry 145 | full | entailed by the first-order theory: `owl_145` |
| owl/bfo-core.ofn | #146 SubClassOf(one-dimensional_spatial_region spatial_region) | `bfoCoreAxioms` entry 146 | full | entailed by the first-order theory: `owl_146` |
| owl/bfo-core.ofn | #147 SubClassOf(one-dimensional_spatial_region ObjectAllValuesFrom(has_continuant_part ObjectUnionOf(zero-dimensional_spatial_region one-dimensional_spatial_region))) | `bfoCoreAxioms` entry 147 | full | entailed by the first-order theory: `owl_147` |
| owl/bfo-core.ofn | #148 SubClassOf(object_aggregate material_entity) | `bfoCoreAxioms` entry 148 | full | entailed by the first-order theory: `owl_148` |
| owl/bfo-core.ofn | #149 SubClassOf(three-dimensional_spatial_region spatial_region) | `bfoCoreAxioms` entry 149 | full | entailed by the first-order theory: `owl_149` |
| owl/bfo-core.ofn | #150 SubClassOf(three-dimensional_spatial_region ObjectAllValuesFrom(has_continuant_part spatial_region)) | `bfoCoreAxioms` entry 150 | full | entailed by the first-order theory: `owl_150` |
| owl/bfo-core.ofn | #151 SubClassOf(site immaterial_entity) | `bfoCoreAxioms` entry 151 | full | entailed by the first-order theory: `owl_151` |
| owl/bfo-core.ofn | #152 SubClassOf(site ObjectAllValuesFrom(continuant_part_of ObjectUnionOf(site material_entity))) | `bfoCoreAxioms` entry 152 | full | entailed by the first-order theory: `owl_152` |
| owl/bfo-core.ofn | #153 SubClassOf(site ObjectAllValuesFrom(has_continuant_part ObjectUnionOf(site continuant_fiat_boundary))) | `bfoCoreAxioms` entry 153 | full | entailed by the first-order theory: `owl_153` |
| owl/bfo-core.ofn | #154 SubClassOf(site ObjectAllValuesFrom(occupies_spatial_region three-dimensional_spatial_region)) | `bfoCoreAxioms` entry 154 | full | entailed by the first-order theory: `owl_154` |
| owl/bfo-core.ofn | #155 SubClassOf(object material_entity) | `bfoCoreAxioms` entry 155 | full | entailed by the first-order theory: `owl_155` |
| owl/bfo-core.ofn | #156 SubClassOf(generically_dependent_continuant continuant) | `bfoCoreAxioms` entry 156 | full | entailed by the first-order theory: `owl_156` |
| owl/bfo-core.ofn | #157 SubClassOf(function disposition) | `bfoCoreAxioms` entry 157 | full | entailed by the first-order theory: `owl_157` |
| owl/bfo-core.ofn | #158 SubClassOf(process_boundary occurrent) | `bfoCoreAxioms` entry 158 | full | entailed by the first-order theory: `owl_158` |
| owl/bfo-core.ofn | #159 SubClassOf(process_boundary ObjectAllValuesFrom(has_occurrent_part process_boundary)) | `bfoCoreAxioms` entry 159 | full | entailed by the first-order theory: `owl_159` |
| owl/bfo-core.ofn | #160 SubClassOf(process_boundary ObjectAllValuesFrom(has_temporal_part process_boundary)) | `bfoCoreAxioms` entry 160 | full | entailed by the first-order theory: `owl_160` |
| owl/bfo-core.ofn | #161 SubClassOf(process_boundary ObjectAllValuesFrom(occurrent_part_of ObjectUnionOf(process process_boundary))) | `bfoCoreAxioms` entry 161 | full | entailed by the first-order theory: `owl_161` |
| owl/bfo-core.ofn | #162 SubClassOf(process_boundary ObjectAllValuesFrom(temporal_part_of ObjectUnionOf(process process_boundary))) | `bfoCoreAxioms` entry 162 | full | entailed by the first-order theory: `owl_162` |
| owl/bfo-core.ofn | #163 SubClassOf(one-dimensional_temporal_region temporal_region) | `bfoCoreAxioms` entry 163 | full | entailed by the first-order theory: `owl_163` |
| owl/bfo-core.ofn | #164 SubClassOf(one-dimensional_temporal_region ObjectAllValuesFrom(has_temporal_part ObjectUnionOf(one-dimensional_temporal_region zero-dimensional_temporal_region))) | `bfoCoreAxioms` entry 164 | full | entailed by the first-order theory: `owl_164` |
| owl/bfo-core.ofn | #165 SubClassOf(one-dimensional_temporal_region ObjectAllValuesFrom(temporal_part_of one-dimensional_temporal_region)) | `bfoCoreAxioms` entry 165 | full | entailed by the first-order theory: `owl_165` |
| owl/bfo-core.ofn | #166 DisjointClasses(one-dimensional_temporal_region zero-dimensional_temporal_region) | `bfoCoreAxioms` entry 166 | full | entailed by the first-order theory: `owl_166` |
| owl/bfo-core.ofn | #167 SubClassOf(material_entity independent_continuant) | `bfoCoreAxioms` entry 167 | full | entailed by the first-order theory: `owl_167` |
| owl/bfo-core.ofn | #168 SubClassOf(material_entity ObjectAllValuesFrom(continuant_part_of material_entity)) | `bfoCoreAxioms` entry 168 | full | entailed by the first-order theory: `owl_168` |
| owl/bfo-core.ofn | #169 SubClassOf(material_entity ObjectAllValuesFrom(has_continuant_part ObjectUnionOf(site material_entity continuant_fiat_boundary))) | `bfoCoreAxioms` entry 169 | full | entailed by the first-order theory: `owl_169` |
| owl/bfo-core.ofn | #170 DisjointClasses(material_entity immaterial_entity) | `bfoCoreAxioms` entry 170 | full | entailed by the first-order theory: `owl_170` |
| owl/bfo-core.ofn | #171 SubClassOf(continuant_fiat_boundary immaterial_entity) | `bfoCoreAxioms` entry 171 | full | entailed by the first-order theory: `owl_171` |
| owl/bfo-core.ofn | #172 SubClassOf(continuant_fiat_boundary ObjectAllValuesFrom(location_of continuant_fiat_boundary)) | `bfoCoreAxioms` entry 172 | full | entailed by the first-order theory: `owl_172` |
| owl/bfo-core.ofn | #173 SubClassOf(continuant_fiat_boundary ObjectAllValuesFrom(has_continuant_part continuant_fiat_boundary)) | `bfoCoreAxioms` entry 173 | full | entailed by the first-order theory: `owl_173` |
| owl/bfo-core.ofn | #174 SubClassOf(immaterial_entity independent_continuant) | `bfoCoreAxioms` entry 174 | full | entailed by the first-order theory: `owl_174` |
| owl/bfo-core.ofn | #175 SubClassOf(fiat_line continuant_fiat_boundary) | `bfoCoreAxioms` entry 175 | full | entailed by the first-order theory: `owl_175` |
| owl/bfo-core.ofn | #176 SubClassOf(fiat_line ObjectAllValuesFrom(has_continuant_part ObjectUnionOf(fiat_line fiat_point))) | `bfoCoreAxioms` entry 176 | full | entailed by the first-order theory: `owl_176` |
| owl/bfo-core.ofn | #177 SubClassOf(relational_quality quality) | `bfoCoreAxioms` entry 177 | full | entailed by the first-order theory: `owl_177` |
| owl/bfo-core.ofn | #178 SubClassOf(fiat_surface continuant_fiat_boundary) | `bfoCoreAxioms` entry 178 | full | entailed by the first-order theory: `owl_178` |
| owl/bfo-core.ofn | #179 SubClassOf(fiat_surface ObjectAllValuesFrom(has_continuant_part continuant_fiat_boundary)) | `bfoCoreAxioms` entry 179 | full | entailed by the first-order theory: `owl_179` |
| owl/bfo-core.ofn | #180 SubClassOf(fiat_point continuant_fiat_boundary) | `bfoCoreAxioms` entry 180 | full | entailed by the first-order theory: `owl_180` |
| owl/bfo-core.ofn | #181 SubClassOf(fiat_point ObjectAllValuesFrom(has_continuant_part fiat_point)) | `bfoCoreAxioms` entry 181 | full | entailed by the first-order theory: `owl_181` |
| owl/bfo-core.ofn | #182 SubClassOf(zero-dimensional_temporal_region temporal_region) | `bfoCoreAxioms` entry 182 | full | entailed by the first-order theory: `owl_182` |
| owl/bfo-core.ofn | #183 SubClassOf(zero-dimensional_temporal_region ObjectAllValuesFrom(has_temporal_part zero-dimensional_temporal_region)) | `bfoCoreAxioms` entry 183 | full | entailed by the first-order theory: `owl_183` |
| owl/bfo-core.ofn | #184 SubClassOf(history process) | `bfoCoreAxioms` entry 184 | full | entailed by the first-order theory: `owl_184` |
| owl/bfo-core.ofn | #185 SubClassOf(temporal_interval one-dimensional_temporal_region) | `bfoCoreAxioms` entry 185 | full | entailed by the first-order theory: `owl_185` |
| owl/bfo-core.ofn | #186 SubClassOf(temporal_instant zero-dimensional_temporal_region) | `bfoCoreAxioms` entry 186 | full | entailed by the first-order theory: `owl_186` |
| owl/bfo-core.ofn | #187 DisjointClasses(independent_continuant specifically_dependent_continuant generically_dependent_continuant) | `bfoCoreAxioms` entry 187 | full | entailed by the first-order theory: `owl_187` |
| owl/bfo-core.ofn | #188 DisjointClasses(spatial_region site continuant_fiat_boundary) | `bfoCoreAxioms` entry 188 | full | entailed by the first-order theory: `owl_188` |
| owl/bfo-core.ofn | #189 DisjointClasses(temporal_region spatiotemporal_region process process_boundary) | `bfoCoreAxioms` entry 189 | full | entailed by the first-order theory: `owl_189` |
| owl/bfo-core.ofn | #190 DisjointClasses(two-dimensional_spatial_region zero-dimensional_spatial_region one-dimensional_spatial_region three-dimensional_spatial_region) | `bfoCoreAxioms` entry 190 | full | entailed by the first-order theory: `owl_190` |
| owl/bfo-core.ofn | #191 DisjointClasses(fiat_line fiat_surface fiat_point) | `bfoCoreAxioms` entry 191 | full | entailed by the first-order theory: `owl_191` |
| 21838-2/README.md | "the OWL implementation of BFO is an approximation to the implementations of BFO in both CLIF and Prover9, which are logically stronger" | `owlOf`, `Entailed`, `bfo_core_owl_entailed` | full | 191 of 192 OWL axioms proved to follow |
| 21838-2/README.md | "axioms in BFO OWL are valid just in case they are provable from one of the stronger BFO implementations" | `Entailed` | simplified | semantic consequence in every model, not syntactic provability (the two agree by completeness of first-order logic, not proved here); only the direction OWL-axiom-follows-from-FOL is addressed |
| 21838-2/README.md | bfo-core.owl renames the -at-some-times relations without the suffix and drops the -at-all-times relations | `owlProp` | full | the 16 time-indexed OWL properties are read as `-at-some-time` |
| common-logic/temporalized-relations.cl [fyy-1] | Reading of `rdf:type` for OWL classes | `owlCls`, `rdfTypeOf`, `rdfType_iff` | full | class `entity` has no universal; read as the predicate `entity` (Observation 4) |
| README.md (Mermaid hierarchy) | The BFO class hierarchy (35 edges) | `readmeParent`, `readme_edges`, `readme_top`, `owl_atomic_subs_eq_readme` | full | agrees with the 33 subclass axioms + [vgn-1] and with the 35 named SubClassOf axioms of bfo-core.ofn |
| 21838-2/README.md | model/model.cl "demonstrates consistency of the BFO common logic implementation by being a satisfying interpretation" | - | omitted | 2,901-line finite model with about 105 elements; checking 4- and 5-variable axioms over it by kernel evaluation is far beyond the budget. Replaced by the weaker check `emptyModel_*` (each module except existence-instantiation is satisfiable on its own) |
| 21838-2/prover9/*.prover9 | The same sub-theories in Prover9 syntax | - | informative | The same theory in another syntax; the README states the correspondence, no further requirement. |
| documentation/axiomatization-pds/*.pdf | The same sub-theories typeset | - | informative | Typeset copy of the CLIF files; the README says they correspond to the CLIF files. |
| owl/bfo-core.owl, bfo-core.ttl | Other serialisations of bfo-core | - | informative | The same ontology in other serialisations; the functional-syntax file is translated. |
| owl/profiles/temporal extensions/.../bfo-temporalized-relations.ofn | OWL version submitted with ISO/IEC 21838-2 (bfo-2020.owl, with -at-all-times and -at-some-times relations) | - | omitted | not reached; its first-order counterpart (the profile definitions) is translated |
| owl/profiles/atemporal | OWL profile without some/all-times relations | - | omitted | not reached; experimental profile |
| .../documentation/reverse-vs-inverse.txt | At-all-times relations: has-participant-at-all-times is the reverse, not the inverse, of participates-in-at-all-times | `reverse_not_inverse`, `riModel_someTime_inverse` | full |  |
| .../documentation/bfo-2020-relations-table.csv | Table of relations with inverse, at-all-times, at-some-time and reverse names | `relationsHeader`, `relationsTable`, `relationsTable_length`, `relationsTable_names_nodup`, `relationsTable_inverse_involutive`, `relationsTable_times` | full | The table is transcribed as data (45 rows, six columns, exact strings); checks: names distinct, inverse of an inverse is the relation, 18 relations have at-all-times and at-some-time versions named by appending the phrase. |
| .../documentation/bfo-2020-terms.csv | Terms, definitions and elucidations in natural language | - | informative | Terms, definitions and elucidations in natural language; no logical content. |
| owl/profiles/temporal extensions/README.md | Rationale and scope of temporal extensions | - | informative | informative |
| common-logic/contributions/allen-relation-definitions.cl, contrib/change/change.cl | Extensions | - | informative | README: "not part of the BFO common logic distribution". |
| release notes, FAQ, SPARQL checks | Change history and quality-control queries | - | informative | informative / tooling |

## Validation

* Transcription: the label lists of every module are checked against the file counts (`<Module>.labels_length`: 105, 9, 38, 23, 46, 16, 25, 26, 11, 19, 9, 7, 8 and 37 for the profile); `allCoreLabels_length` (342), `sharedLabels_twice`, `other_labels_once` and `distinct_core_axioms` (328) prove the sharing pattern; `temporalized_disjoint` shows the profile shares no label with the core. `bfoCoreAxioms_length` (192).
* [xtf-1]: `xtf_1_pairs_length` (595 = 35·34/2), `xtf_1_pairs_complete`, `xtf_1_pairs_ne`, `xtf_1_iff_injective`.
* README hierarchy: `readme_edges` (each of the 33 edges between universals is a subclass axiom of `universal-declaration.cl`), `readme_top` ([vgn-1] for continuant and occurrent), `owl_atomic_subs_eq_readme` (the 35 named SubClassOf axioms of `bfo-core.ofn` are exactly the README edges).
* Stated consequences: `ibk_1_consequence` (the consequence stated in the comment of [ibk-1]); `aqu_1_of_aeu_zdq` ([aqu-1] is redundant); `precedes_irrefl`, `precedes_antisymm`, `precedes_strictOrder`; `properContinuantPart_irrefl`, `properOccurrentPart_irrefl`; `continuantPart_trans` (transitivity at a single time from [bdd-1], [njq-1], [plp-1]); `occurrentPart_partialOrder`.
* Satisfiability: `emptyModel_<Module>` for the twelve modules other than existence-instantiation, `emptyModel_ei_rest` (8 of its 9 axioms), `emptyModel_not_mbf_1` ([mbf-1] fails); `canonicalT_temporalized` (the profile is a definitional, hence conservative, extension of any interpretation).
* Relation to the OWL version: `owl_0` ... `owl_191` except `owl_30`, collected in `bfo_core_owl_entailed`; general lemmas `rdfType_of_rigid`, `rdfType_of_occ` (rigidity of occurrent types from [ayr-2], [bee-1], [oap-1]), `rdfType_sub`, `rdfType_disj`, `someTime_inverse`, `someTime_sub`.
* Profile documentation: `reverse_not_inverse` (four-element example from `reverse-vs-inverse.txt`), `riModel_xjr_1`, `riModel_someTime_inverse`.
* The documents contain no worked examples and there is no official test suite.
* `#print axioms` (scratch file outside the repository) for `bfo_core_owl_entailed`, `emptyModel_UniversalDeclaration`, `emptyModel_TemporalRegion`, `xtf_1_iff_injective`, `owl_atomic_subs_eq_readme`, `readme_edges`, `distinct_core_axioms`, `continuantPart_trans`, `reverse_not_inverse`, `owl_6`, `owl_189`: only `propext`, `Classical.choice`, `Quot.sound` (several use none).

## Stated claims not proved

* `21838-2/README.md`: `model/model.cl` "demonstrates consistency of the BFO common logic implementation by being a satisfying interpretation". Not checked (Observation 6); consistency of the whole theory is not shown in Lean.
* `21838-2/README.md`: OWL axioms are valid just in case provable from the first-order implementations. Proved, as semantic consequence under the reading `owlOf`, for 191 of 192 axioms; `ObjectPropertyDomain(exists at, entity)` not proved (Observation 3).
* `21838-2/README.md`: "the BFO OWL is incomplete, in the sense that there are potentially provably true OWL axioms that it does not contain". Not addressed.
* `21838-2/README.md` (`documentation/axiomatization-pds`): the PDFs and the Prover9 files "correspond to" the CLIF files. Not compared.
* `contributions/README.md`: contributions "should be verified to be consistent" with the first-order implementations. Not addressed (contributions not translated).

## Observations

1. "If one occurrent is part of another, then the temporal region on which the former projects is a part of the temporal region on which the latter projects [ybr-1]" (`occurrent-mereology.cl`). The formula says only `(forall (t) (if (exists-at o1 t) (exists-at o2 t)))`, with no temporal projection. Choice: the formula is transcribed; the comment is kept as the doc comment. Narrow (comment does not match formula). New.
2. "precedes is antisymmetric [hew-1]" (`order.cl`). The formula `(if (precedes a b) (not (precedes b a)))` is asymmetry, which is stronger; `precedes_antisymm` shows it implies antisymmetry. Choice: formula transcribed. Narrow (wording). New.
3. "ObjectPropertyDomain(<BFO_0000108> <BFO_0000001>)" (`bfo-core.ofn`, exists at has domain entity), together with "axioms in BFO OWL are valid just in case they are provable from one of the stronger BFO implementations" (`21838-2/README.md`). In the CLIF files, `entity` is a unary predicate that is only implied by instantiating continuant or occurrent ([vgn-1]); `exists-at` gives `particular` ([oap-1]) and an instantiated universal ([bee-1]), but no axiom says that this universal is, or is subsumed by, continuant or occurrent. We found no derivation, and did not prove that none exists. Choice: the axiom is left unproved (`bfo_core_owl_entailed` excludes position 30). Possible defect in normative text (the OWL file relative to its stated validity criterion), not established. New.
4. "Entity is either universal or particular, so not all are instantiated. Instead make a predicate 'entity' analogous to particular universal [vgn-1]" (`universal-declaration.cl`). The OWL class `entity` (BFO_0000001) therefore has no universal to which the `rdf-type` reading of [fyy-1] can apply. Choice: `owlCls` maps `entity` to the predicate `entity`. Narrow (ambiguity in the stated relation). New.
5. "rdf:type is interpreted as meaning an instance is a given type whenever it exists, and that the instance exists at some point. [fyy-1]" with formula `(rdf-type c i)`: the class comes first, the reverse of the RDF triple order. Choice: transcribed as written; `owlCls` applies it with the class first. Narrow. New.
6. "Provides, in CLIF, model.cl that demonstrates consistency of the BFO common logic implementation by being a satisfying interpretation" (`21838-2/README.md`). `model.cl` is headed "generated 2026/10/05", the axiom files "generated 2026/10/06" (the commit updates the axiomatisation), so the model may predate the last axiom changes. Choice: not checked (too large for kernel evaluation); recorded as a stated claim not proved. Narrow, unverified. New.
7. "This directory contains documentation reflecting the requirements of ISO/IEC 21838-2:2020" (`21838-2/README.md`; also `owl/README.md`). The standard is ISO/IEC 21838-2:2021. Choice: none needed. Narrow (wording). New.
8. "If a temporal-part-of b then if a is an instance of one-dimensional-temporal-region then b is an instance of one-dimensional-temporal-region [mei-2]": temporal-region axioms use the pattern `(instance-of x temporal-region x)`, the region being its own time index ([tvx-3] "temporal regions are instances at themselves"), while most other axioms use an independent time variable. Choice: transcribed literally; the bridge lemmas use [tvx-3] to move between the two forms (`owl_125`, `owl_164`). None (convention, consistent).
9. The 595 inequalities of [xtf-1] are one CLIF conjunction. Choice: transcribed as the same conjunction indexed by a list, with `xtf_1_iff_injective`. None.
