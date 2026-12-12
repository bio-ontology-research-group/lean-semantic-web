import Owl2Verify.SemWeb.Full.Sssom.Hashing
/-!
  Owl2Verify.SemWeb.Full.Sssom.TsvExamples

  The SSSOM/TSV examples of the specification, read with the reference YAML parser:

  * the embedded and the external form of the FOODON example ("Examples" of SSSOM/TSV), read to
    the same set, which the canonical writer writes back character for character
    (`foodon_canonical`);
  * the two illegal metadata blocks ("Invalid examples");
  * the single-scalar form of a multi-valued slot, forbidden YAML features, extension
    definitions that a reader must ignore, the pre-1.0 compatibility tables;
  * the record of the inference page ("Referring to Evidence") and the version rule.

  Tabs: the published examples render column separators as runs of spaces; the data below use
  U+0009 between columns.
-/

namespace Owl2Verify.SemWeb.Full.Sssom

/-- The FOODON example in embedded mode (spec-formats-tsv, "Examples"). -/
def foodonTsv : List Char :=
  chars! "#curie_map:\n#  FOODON: http://purl.obolibrary.org/obo/FOODON_\n#  KF_FOOD: https://kewl-foodie.inc/food/\n#  orcid: https://orcid.org/\n#mapping_set_id: https://w3id.org/sssom/tutorial/example1.sssom.tsv\n#mapping_set_description: Manually curated alignment of KEWL FOODIE INC internal food and nutrition database with Food Ontology (FOODON). Intended to be used for ontological analysis and grouping of KEWL FOODIE INC related data.\n#license: https://creativecommons.org/licenses/by/4.0/\n#mapping_date: 2022-05-02\nsubject_id\tsubject_label\tpredicate_id\tobject_id\tobject_label\tmapping_justification\tauthor_id\tconfidence\tcomment\nKF_FOOD:F001\tapple\tskos:exactMatch\tFOODON:00002473\tapple (whole)\tsemapv:ManualMappingCuration\torcid:0000-0002-7356-1779\t0.95\t\"We could map to FOODON:03310788 instead to cover sliced apples, but only \"\"whole\"\" apple types exist.\"\nKF_FOOD:F002\tgala\tskos:exactMatch\tFOODON:00003348\tGala apple (whole)\tsemapv:ManualMappingCuration\torcid:0000-0002-7356-1779\t1\t\nKF_FOOD:F003\tpink\tskos:exactMatch\tFOODON:00004186\tPink apple (whole)\tsemapv:ManualMappingCuration\torcid:0000-0002-7356-1779\t0.9\t\"We could map to FOODON:00004187 instead which more specifically refers to \"\"raw\"\" Pink apples. Decided against to be consistent with other mapping choices.\"\nKF_FOOD:F004\tbraeburn\tskos:broadMatch\tFOODON:00002473\tapple (whole)\tsemapv:ManualMappingCuration\torcid:0000-0002-7356-1779\t1\t\n"

/-- The same set in external metadata mode: the metadata file. -/
def foodonYml : List Char :=
  chars! "curie_map:\n  FOODON: http://purl.obolibrary.org/obo/FOODON_\n  KF_FOOD: https://kewl-foodie.inc/food/\n  orcid: https://orcid.org/\nmapping_set_id: https://w3id.org/sssom/tutorial/example1.sssom.tsv\nmapping_set_description: Manually curated alignment of KEWL FOODIE INC internal food and nutrition database with Food Ontology (FOODON). Intended to be used for ontological analysis and grouping of KEWL FOODIE INC related data.\nlicense: https://creativecommons.org/licenses/by/4.0/\nmapping_date: 2022-05-02\n"

/-- The external mode's TSV file (the mappings block of `foodonTsv`). -/
def foodonMappings : List Char := joinWith '\n' (splitBlocks (lines foodonTsv)).2 ++ ['\n']

/-- The embedded example is read: four mappings, every identifier a declared CURIE. -/
theorem foodon_reads :
    ((readEmbeddedL refYaml {} foodonTsv).map fun ms => (ms.mappings.length, tsvIdentifiersOk ms)) =
    some (4, true) := by decide +kernel

/-- Embedded and external mode give the same set. -/
theorem foodon_external_same :
    readExternal refYaml {} foodonYml foodonMappings = readEmbeddedL refYaml {} foodonTsv := by
  decide +kernel

/-- After propagation every record has the set's `mapping_date` ("MUST be interpreted as if all
mappings within the set had that same value"). -/
theorem foodon_propagated :
    ((readTsvL refYaml {} foodonTsv).map fun ms =>
      (ms.mappings.map (·.get .mapping_date), ms.info.has .mapping_date)) =
    some (List.replicate 4 [Atom.date ⟨2022, 5, 2⟩], false) := by decide +kernel

/-- Every record satisfies the model's conditions, and the set-level ones hold. -/
theorem foodon_valid :
    ((readTsvL refYaml {} foodonTsv).map fun ms =>
      (ms.mappings.all (MappingOk .v1_0 (fun _ => true) ms.curieMap),
       setMetaOk .v1_0 ms, curieMapOk ms.curieMap, versionDeclOk ms)) =
    some (true, true, true, true) := by decide +kernel

/-- The canonical writer, applied to the set read (and propagated) from the example, condenses
`mapping_date` again and writes the example back character for character: the published
example is in canonical form. -/
theorem foodon_canonical :
    (readTsvL refYaml {} foodonTsv).map writeCanonicalL = some foodonTsv := by decide +kernel

/-! ## Invalid examples -/

/-- "Illegal case 1: the metadata block cannot contains comments that are not part of the
metadata" (the comment line has one space after `#`, the next line none). -/
def illegal1 : List Char :=
  chars! "# This is a comment that does not belong here.\n#curie_map:\n#  HP: \"http://purl.obolibrary.org/obo/HP_\"\n#  MP: \"http://purl.obolibrary.org/obo/MP_\"\n#  orcid: \"https://orcid.org/\"\n# This is another comment that also does not belong here.\n#creator_id:\n#  - \"orcid:0000-0002-7356-1779\"\n"

theorem illegal1_rejected : metaSpacingOk (splitBlocks (lines illegal1)).1 = false ∧
    readEmbeddedL refYaml {} illegal1 = none := by decide +kernel

/-- "Illegal case 2: there should be no empty lines": the empty line ends the metadata block,
and the mappings block then starts with an empty line instead of the header. -/
def illegal2 : List Char :=
  chars! "#curie_map:\n#  HP: \"http://purl.obolibrary.org/obo/HP_\"\n#  MP: \"http://purl.obolibrary.org/obo/MP_\"\n#  orcid: \"https://orcid.org/\"\n\n#creator_id:\n#  - \"orcid:0000-0002-7356-1779\"\n"

theorem illegal2_rejected : (splitBlocks (lines illegal2)).2.head? = some [] ∧
    readEmbeddedL refYaml {} illegal2 = none := by decide +kernel

/-! ## Metadata block details -/

private def mini (metaLines : List Char) : List Char :=
  metaLines ++ chars! "#mapping_set_id: https://example.org/s\n#license: https://example.org/l\nsubject_id\tpredicate_id\tobject_id\tmapping_justification\nORCID:1\tskos:exactMatch\tORCID:2\tsemapv:LexicalMatching\n"

/-- "a multi-valued slot that happens to contain a single value MAY be serialised as a scalar
value ... SSSOM/TSV parsers SHOULD accept it": the scalar form and the block-sequence form are
read to the same set. -/
theorem scalar_multivalued_accepted :
    readEmbeddedL refYaml {} (mini (chars! "#curie_map:\n#  ORCID: https://orcid.org/\n#creator_id: \"ORCID:1111-2222-3333-4444\"\n")) =
    readEmbeddedL refYaml {} (mini (chars! "#curie_map:\n#  ORCID: https://orcid.org/\n#creator_id:\n#  - \"ORCID:1111-2222-3333-4444\"\n")) ∧
    (readEmbeddedL refYaml {} (mini (chars! "#curie_map:\n#  ORCID: https://orcid.org/\n#creator_id: [ \"ORCID:1111-2222-3333-4444\" ]\n"))).map (·.info.get .creator_id) =
    some [.ref "ORCID:1111-2222-3333-4444"] := by decide +kernel

/-- Forbidden YAML features (an anchor here) are rejected by this reader. -/
theorem anchor_rejected :
    readEmbeddedL refYaml {} (mini (chars! "#curie_map:\n#  ORCID: &p https://orcid.org/\n")) = none := by
  decide +kernel

/-- Undeclared prefix: "SSSOM/TSV parsers MUST reject a file with undeclared, non-built-in
prefix names". -/
theorem undeclared_prefix_rejected :
    readTsvL refYaml {} (mini (chars! "#curie_map:\n#  XX: https://example.org/\n")) = none := by
  decide +kernel

/-- Extension definitions a reader "MUST" ignore: no `slot_name`; a `slot_name` that is not an
NCName; unexpected keys; a property whose prefix is not declared. Only `ext_ok` survives, and
its column is read; the column of an ignored definition is discarded. -/
def extTsv : List Char :=
  chars! "#curie_map:\n#  EX: https://example.org/p/\n#mapping_set_id: https://example.org/s\n#license: https://example.org/l\n#extension_definitions:\n#  - property: EX:a\n#  - slot_name: ext:bad\n#  - slot_name: ext_extra\n#    property: EX:c\n#    comment: unexpected\n#  - slot_name: ext_undeclared\n#    property: ZZ:d\n#  - slot_name: ext_ok\n#    property: EX:e\n#    type_hint: xsd:integer\nsubject_id\tpredicate_id\tobject_id\tmapping_justification\text_extra\text_ok\nEX:1\tskos:exactMatch\tEX:2\tsemapv:LexicalMatching\tfoo\t42\n"

theorem ext_defs_validated :
    ((readEmbeddedL refYaml {} extTsv).map fun ms =>
      (ms.extDefs.map ExtDef.slotName, ms.mappings.map Rec.ext)) =
    some ([some "ext_ok"], [[("ext_ok", Atom.int 42)]]) := by decide +kernel

/-- With undefined extensions supported, an undefined column is kept with the implicit
definition (`http://sssom.invalid/` property). -/
theorem undefined_extension_kept :
    ((readEmbeddedL refYaml { undefinedExt := true } extTsv).map fun ms =>
      ms.mappings.map fun r => r.ext.map fun (k, _) => extProperty ms.curieMap (defFor ms.extDefs k)) =
    some [["http://sssom.invalid/ext_extra", "https://example.org/p/e"]] := by decide +kernel

/-! ## Compatibility with pre-1.0 versions -/

/-- The `match_type` table yields, for `Logical`, the value `semapv:LogicalMatching`, which the
schema's `pattern` for `mapping_justification` does not admit (the vocabulary term in the
pattern is `semapv:LogicalReasoning`); the other five converted values are admitted. -/
theorem legacy_logical_not_admitted :
    matchTypeMap "Logical" = some "semapv:LogicalMatching" ∧
    justificationMatches "semapv:LogicalMatching" = false ∧
    (["Lexical", "HumanCurated", "Complex", "Unspecified", "SemanticSimilarity"].all fun v =>
      ((matchTypeMap v).map justificationMatches) == some true) = true := by decide +kernel

/-- A pre-1.0 row with `match_type` and `match_term_type` is converted. -/
theorem legacy_row :
    legacyRow [("subject_id", "X:1"), ("match_type", "Lexical"), ("match_term_type", "ClassMatch"),
               ("semantic_similarity_score", "0.5")] =
    some [("subject_id", "X:1"), ("mapping_justification", "semapv:LexicalMatching"),
          ("subject_type", "owl class"), ("object_type", "owl class"), ("similarity_score", "0.5")] := by
  decide +kernel

/-- "Any other value in the match_type slot MUST be treated as an error." -/
example : legacyRow [("match_type", "Fuzzy")] = none := by decide +kernel

/-! ## The inference page's record set ("Referring to Evidence") -/

/-- The first example of the inference page (metadata as published, the table as TSV). Note
the `# ` prefix with one space and the `#  - ` sequence line. -/
def derivedTsv : List Char :=
  chars! "# curie_map:\n#   cas:    https://commonchemistry.cas.org/detail?cas_rn=\n#   CHEBI: http://purl.obolibrary.org/obo/CHEBI_\n#   mesh: http://id.nlm.nih.gov/mesh/\n#   orcid: https://orcid.org/\n#   semapv: https://w3id.org/semapv/vocab/\n#   skos: http://www.w3.org/2004/02/skos/core#\n#   mapping: https://example.com/mapping/\n# license: https://creativecommons.org/publicdomain/zero/1.0/\n# mapping_set_id: https://github.com/mapping-commons/sssom/blob/master/examples/schema/derived_from.sssom.tsv\n# creator_id:\n#  - orcid:0000-0003-4423-4370\nsubject_id\tsubject_label\tpredicate_id\tobject_id\tobject_label\tmapping_justification\tderived_from\tcomment\nmesh:C000089\tammeline\tskos:exactMatch\tCHEBI:28646\tammeline\tsemapv:ManualMappingCuration\t\t\nCHEBI:28646\tammeline\tskos:exactMatch\tcas:645-92-1\tAmmeline\tsemapv:ManualMappingCuration\t\t\nmesh:C000089\tammeline\tskos:exactMatch\tcas:645-92-1\tAmmeline\tsemapv:MappingChaining\tmapping:36a1f9244ea7641a90987c82f33c25c0c13712ee8f48207b2a0825f8a4e4e26a|mapping:bb768f0b1e1643298f4df1a381001f6ed68fcc8fff49b371f0235b51dbab9e1e\tthis example needs to refer to the first two mappings in this table by mapping sameness identifier\nCHEBI:28646\tammeline\tskos:exactMatch\tmesh:C000089\tAmmeline\tsemapv:MappingInversion\tmapping:36a1f9244ea7641a90987c82f33c25c0c13712ee8f48207b2a0825f8a4e4e26a\tthis example just needs to refer to the first mapping in this table by the mapping sameness identifier\n"

/-- The set is read (under the reading of the spacing rule in `metaSpacingOk`); every record is
valid for version 1.1; but `derived_from` was added in 1.1 and the set has no `sssom_version`,
so the version rule ("MUST be set to the lowest version that defines all the slots effectively
used") is not met. -/
theorem derived_example :
    ((readTsvL refYaml {} derivedTsv).map fun ms =>
      (ms.mappings.length, ms.mappings.all (MappingOk .v1_1 (fun _ => true) ms.curieMap),
       requiredVersion ms, versionDeclOk ms)) =
    some (4, true, .v1_1, false) := by decide +kernel

/-- Hashing test vector 2 uses `record_id` (added in 1.1) without `sssom_version`: it too misses
the version rule. -/
theorem tv2_version :
    ((readTsvL refYaml {} tv2).map fun ms => (requiredVersion ms, versionDeclOk ms)) =
    some (.v1_1, false) := by decide +kernel

end Owl2Verify.SemWeb.Full.Sssom
