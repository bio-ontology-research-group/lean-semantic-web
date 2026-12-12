import Owl2Verify.SemWeb.Full.LdPatch.TestSuiteBase

/-! LD Patch test suite, manifest `turtle/manifest-ldpatch.ttl` (eval2): one theorem per test (see `TestSuiteBase`). -/

namespace Owl2Verify.SemWeb.Full.LdPatch.TestSuite
open Owl2Verify.SemWeb.Full.LdPatch

/-- `literal_with_escaped_LINE_FEED__reverted` (PositiveEvaluationTest, `turtle/literal_with_escaped_LINE_FEED.rev.ldpatch`). -/
theorem t_literal_with_escaped_LINE_FEED__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\n\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '\\n' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_numeric_escape4` (PositiveEvaluationTest, `turtle/literal_with_numeric_escape4.ldpatch`). -/
theorem t_literal_with_numeric_escape4 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '\\u006F' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"o\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_numeric_escape4__reverted` (PositiveEvaluationTest, `turtle/literal_with_numeric_escape4.rev.ldpatch`). -/
theorem t_literal_with_numeric_escape4__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"o\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '\\u006F' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_numeric_escape8` (PositiveEvaluationTest, `turtle/literal_with_numeric_escape8.ldpatch`). -/
theorem t_literal_with_numeric_escape8 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '\\U0000006F' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"o\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_numeric_escape8__reverted` (PositiveEvaluationTest, `turtle/literal_with_numeric_escape8.rev.ldpatch`). -/
theorem t_literal_with_numeric_escape8__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"o\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '\\U0000006F' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `localName_with_assigned_nfc_PN_CHARS_BASE_character_boundaries` (PositiveEvaluationTest, `turtle/localName_with_assigned_nfc_PN_CHARS_BASE_character_boundaries.ldpatch`). -/
theorem t_localName_with_assigned_nfc_PN_CHARS_BASE_character_boundaries : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/> .\nAdd {\n<http://a.example/s> <http://a.example/p> p:AZazÀÖØöø˿Ͱͽ΄῾‌‍⁰↉Ⰰ⿕、ퟻ﨎ﷇﷰ￯𐀀󠇯 .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/AZaz\\u00C0\\u00D6\\u00D8\\u00F6\\u00F8\\u02FF\\u0370\\u037D\\u0384\\u1FFE\\u200C\\u200D\\u2070\\u2189\\u2C00\\u2FD5\\u3001\\uD7FB\\uFA0E\\uFDC7\\uFDF0\\uFFEF\\U00010000\\U000E01EF> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `localName_with_assigned_nfc_PN_CHARS_BASE_character_boundaries__reverted` (PositiveEvaluationTest, `turtle/localName_with_assigned_nfc_PN_CHARS_BASE_character_boundaries.rev.ldpatch`). -/
theorem t_localName_with_assigned_nfc_PN_CHARS_BASE_character_boundaries__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/AZaz\\u00C0\\u00D6\\u00D8\\u00F6\\u00F8\\u02FF\\u0370\\u037D\\u0384\\u1FFE\\u200C\\u200D\\u2070\\u2189\\u2C00\\u2FD5\\u3001\\uD7FB\\uFA0E\\uFDC7\\uFDF0\\uFFEF\\U00010000\\U000E01EF> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/> .\nDelete {\n<http://a.example/s> <http://a.example/p> p:AZazÀÖØöø˿Ͱͽ΄῾‌‍⁰↉Ⰰ⿕、ퟻ﨎ﷇﷰ￯𐀀󠇯 .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `localName_with_assigned_nfc_bmp_PN_CHARS_BASE_character_boundaries` (PositiveEvaluationTest, `turtle/localName_with_assigned_nfc_bmp_PN_CHARS_BASE_character_boundaries.ldpatch`). -/
theorem t_localName_with_assigned_nfc_bmp_PN_CHARS_BASE_character_boundaries : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/> .\nAdd {\n<http://a.example/s> <http://a.example/p> p:AZazÀÖØöø˿Ͱͽ΄῾‌‍⁰↉Ⰰ⿕、ퟻ﨎ﷇﷰ￯ .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/AZaz\\u00C0\\u00D6\\u00D8\\u00F6\\u00F8\\u02FF\\u0370\\u037D\\u0384\\u1FFE\\u200C\\u200D\\u2070\\u2189\\u2C00\\u2FD5\\u3001\\uD7FB\\uFA0E\\uFDC7\\uFDF0\\uFFEF> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `localName_with_assigned_nfc_bmp_PN_CHARS_BASE_character_boundaries__reverted` (PositiveEvaluationTest, `turtle/localName_with_assigned_nfc_bmp_PN_CHARS_BASE_character_boundaries.rev.ldpatch`). -/
theorem t_localName_with_assigned_nfc_bmp_PN_CHARS_BASE_character_boundaries__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/AZaz\\u00C0\\u00D6\\u00D8\\u00F6\\u00F8\\u02FF\\u0370\\u037D\\u0384\\u1FFE\\u200C\\u200D\\u2070\\u2189\\u2C00\\u2FD5\\u3001\\uD7FB\\uFA0E\\uFDC7\\uFDF0\\uFFEF> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/> .\nDelete {\n<http://a.example/s> <http://a.example/p> p:AZazÀÖØöø˿Ͱͽ΄῾‌‍⁰↉Ⰰ⿕、ퟻ﨎ﷇﷰ￯ .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `localName_with_leading_digit` (PositiveEvaluationTest, `turtle/localName_with_leading_digit.ldpatch`). -/
theorem t_localName_with_leading_digit : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nAdd {\np:0 <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://a.example/0> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `localName_with_leading_digit__reverted` (PositiveEvaluationTest, `turtle/localName_with_leading_digit.rev.ldpatch`). -/
theorem t_localName_with_leading_digit__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/0> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nDelete {\np:0 <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `localName_with_leading_underscore` (PositiveEvaluationTest, `turtle/localName_with_leading_underscore.ldpatch`). -/
theorem t_localName_with_leading_underscore : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nAdd {\np:_ <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://a.example/_> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `localName_with_leading_underscore__reverted` (PositiveEvaluationTest, `turtle/localName_with_leading_underscore.rev.ldpatch`). -/
theorem t_localName_with_leading_underscore__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/_> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nDelete {\np:_ <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `localName_with_nfc_PN_CHARS_BASE_character_boundaries` (PositiveEvaluationTest, `turtle/localName_with_nfc_PN_CHARS_BASE_character_boundaries.ldpatch`). -/
theorem t_localName_with_nfc_PN_CHARS_BASE_character_boundaries : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/> .\nAdd {\n<http://a.example/s> <http://a.example/p> p:AZazÀÖØöø˿ͰͽͿ῿‌‍⁰↏Ⰰ⿯、퟿﨎﷏ﷰ￯𐀀󯿽 .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/AZaz\\u00C0\\u00D6\\u00D8\\u00F6\\u00F8\\u02FF\\u0370\\u037D\\u037F\\u1FFF\\u200C\\u200D\\u2070\\u218F\\u2C00\\u2FEF\\u3001\\uD7FF\\uFA0E\\uFDCF\\uFDF0\\uFFEF\\U00010000\\U000EFFFD> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `localName_with_nfc_PN_CHARS_BASE_character_boundaries__reverted` (PositiveEvaluationTest, `turtle/localName_with_nfc_PN_CHARS_BASE_character_boundaries.rev.ldpatch`). -/
theorem t_localName_with_nfc_PN_CHARS_BASE_character_boundaries__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/AZaz\\u00C0\\u00D6\\u00D8\\u00F6\\u00F8\\u02FF\\u0370\\u037D\\u037F\\u1FFF\\u200C\\u200D\\u2070\\u218F\\u2C00\\u2FEF\\u3001\\uD7FF\\uFA0E\\uFDCF\\uFDF0\\uFFEF\\U00010000\\U000EFFFD> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/> .\nDelete {\n<http://a.example/s> <http://a.example/p> p:AZazÀÖØöø˿ͰͽͿ῿‌‍⁰↏Ⰰ⿯、퟿﨎﷏ﷰ￯𐀀󯿽 .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `localName_with_non_leading_extras` (PositiveEvaluationTest, `turtle/localName_with_non_leading_extras.ldpatch`). -/
theorem t_localName_with_non_leading_extras : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nAdd {\np:a·̀ͯ‿.⁀ <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://a.example/a\\u00b7\\u0300\\u036f\\u203f\\u002e\\u2040> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `localName_with_non_leading_extras__reverted` (PositiveEvaluationTest, `turtle/localName_with_non_leading_extras.rev.ldpatch`). -/
theorem t_localName_with_non_leading_extras__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/a\\u00b7\\u0300\\u036f\\u203f\\u002e\\u2040> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nDelete {\np:a·̀ͯ‿.⁀ <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `localname_with_COLON` (PositiveEvaluationTest, `turtle/localname_with_COLON.ldpatch`). -/
theorem t_localname_with_COLON : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nAdd {\np:s: <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://a.example/s:> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `localname_with_COLON__reverted` (PositiveEvaluationTest, `turtle/localname_with_COLON.rev.ldpatch`). -/
theorem t_localname_with_COLON__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s:> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nDelete {\np:s: <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `negative_numeric` (PositiveEvaluationTest, `turtle/negative_numeric.ldpatch`). -/
theorem t_negative_numeric : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> -1 .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"-1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `negative_numeric__reverted` (PositiveEvaluationTest, `turtle/negative_numeric.rev.ldpatch`). -/
theorem t_negative_numeric__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"-1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> -1 .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `nested_blankNodePropertyLists` (PositiveEvaluationTest, `turtle/nested_blankNodePropertyLists.ldpatch`). -/
theorem t_nested_blankNodePropertyLists : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n[ <http://a.example/p1> [ <http://a.example/p2> <http://a.example/o2> ] ; <http://a.example/p> <http://a.example/o> ].\n} .\n")
    (cps! "_:b1 <http://a.example/p1> _:b2 .\n_:b2 <http://a.example/p2> <http://a.example/o2> .\n_:b1 <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 1, .orig (cps! "b2")), (.fresh 0, .orig (cps! "b1"))] = true := by decide +kernel

/-- `nested_collection` (PositiveEvaluationTest, `turtle/nested_collection.ldpatch`). -/
theorem t_nested_collection : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> ((1)) .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> _:outerEl1 .\n_:outerEl1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> _:innerEl1 .\n_:innerEl1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n_:innerEl1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> .\n_:outerEl1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "innerEl1")), (.fresh 1, .orig (cps! "outerEl1"))] = true := by decide +kernel

/-- `number_sign_following_PNAME_NS` (PositiveEvaluationTest, `turtle/number_sign_following_PNAME_NS.ldpatch`). -/
theorem t_number_sign_following_PNAME_NS : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nAdd {\n<http://a.example/s> <http://a.example/p> p:\\#numbersign\n.\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/#numbersign> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `number_sign_following_PNAME_NS__reverted` (PositiveEvaluationTest, `turtle/number_sign_following_PNAME_NS.rev.ldpatch`). -/
theorem t_number_sign_following_PNAME_NS__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/#numbersign> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nDelete {\n<http://a.example/s> <http://a.example/p> p:\\#numbersign\n.\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `number_sign_following_localName` (PositiveEvaluationTest, `turtle/number_sign_following_localName.ldpatch`). -/
theorem t_number_sign_following_localName : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/> .\nAdd {\n<http://a.example/s> <http://a.example/p> p:o\\#numbersign\n.\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o#numbersign> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `number_sign_following_localName__reverted` (PositiveEvaluationTest, `turtle/number_sign_following_localName.rev.ldpatch`). -/
theorem t_number_sign_following_localName__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o#numbersign> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/> .\nDelete {\n<http://a.example/s> <http://a.example/p> p:o\\#numbersign\n.\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `numeric_with_leading_0` (PositiveEvaluationTest, `turtle/numeric_with_leading_0.ldpatch`). -/
theorem t_numeric_with_leading_0 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> 01 .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"01\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `numeric_with_leading_0__reverted` (PositiveEvaluationTest, `turtle/numeric_with_leading_0.rev.ldpatch`). -/
theorem t_numeric_with_leading_0__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"01\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> 01 .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `objectList_with_two_objects` (PositiveEvaluationTest, `turtle/objectList_with_two_objects.ldpatch`). -/
theorem t_objectList_with_two_objects : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> <http://a.example/o1>, <http://a.example/o2> .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o1> .\n<http://a.example/s> <http://a.example/p> <http://a.example/o2> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `objectList_with_two_objects__reverted` (PositiveEvaluationTest, `turtle/objectList_with_two_objects.rev.ldpatch`). -/
theorem t_objectList_with_two_objects__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o1> .\n<http://a.example/s> <http://a.example/p> <http://a.example/o2> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> <http://a.example/o1>, <http://a.example/o2> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `old_style_prefix` (PositiveEvaluationTest, `turtle/old_style_prefix.ldpatch`). -/
theorem t_old_style_prefix : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nAdd {\np:s <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `old_style_prefix__reverted` (PositiveEvaluationTest, `turtle/old_style_prefix.rev.ldpatch`). -/
theorem t_old_style_prefix__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nDelete {\np:s <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `percent_escaped_localName` (PositiveEvaluationTest, `turtle/percent_escaped_localName.ldpatch`). -/
theorem t_percent_escaped_localName : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nAdd {\np:%25 <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://a.example/%25> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `percent_escaped_localName__reverted` (PositiveEvaluationTest, `turtle/percent_escaped_localName.rev.ldpatch`). -/
theorem t_percent_escaped_localName__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/%25> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nDelete {\np:%25 <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `positive_numeric` (PositiveEvaluationTest, `turtle/positive_numeric.ldpatch`). -/
theorem t_positive_numeric : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> +1 .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"+1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `positive_numeric__reverted` (PositiveEvaluationTest, `turtle/positive_numeric.rev.ldpatch`). -/
theorem t_positive_numeric__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"+1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> +1 .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `predicateObjectList_with_two_objectLists` (PositiveEvaluationTest, `turtle/predicateObjectList_with_two_objectLists.ldpatch`). -/
theorem t_predicateObjectList_with_two_objectLists : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p1> <http://a.example/o1>; <http://a.example/p2> <http://a.example/o2> .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p1> <http://a.example/o1> .\n<http://a.example/s> <http://a.example/p2> <http://a.example/o2> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `predicateObjectList_with_two_objectLists__reverted` (PositiveEvaluationTest, `turtle/predicateObjectList_with_two_objectLists.rev.ldpatch`). -/
theorem t_predicateObjectList_with_two_objectLists__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p1> <http://a.example/o1> .\n<http://a.example/s> <http://a.example/p2> <http://a.example/o2> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p1> <http://a.example/o1>; <http://a.example/p2> <http://a.example/o2> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `prefix_only_IRI` (PositiveEvaluationTest, `turtle/prefix_only_IRI.ldpatch`). -/
theorem t_prefix_only_IRI : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/s>.\nAdd {\np: <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `prefix_only_IRI__reverted` (PositiveEvaluationTest, `turtle/prefix_only_IRI.rev.ldpatch`). -/
theorem t_prefix_only_IRI__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/s>.\nDelete {\np: <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `prefix_reassigned_and_used` (PositiveEvaluationTest, `turtle/prefix_reassigned_and_used.ldpatch`). -/
theorem t_prefix_reassigned_and_used : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\n@prefix p: <http://b.example/>.\nAdd {\np:s <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://b.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `prefix_reassigned_and_used__reverted` (PositiveEvaluationTest, `turtle/prefix_reassigned_and_used.rev.ldpatch`). -/
theorem t_prefix_reassigned_and_used__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://b.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\n@prefix p: <http://b.example/>.\nDelete {\np:s <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `prefix_with_PN_CHARS_BASE_character_boundaries` (PositiveEvaluationTest, `turtle/prefix_with_PN_CHARS_BASE_character_boundaries.ldpatch`). -/
theorem t_prefix_with_PN_CHARS_BASE_character_boundaries : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix AZazÀÖØöø˿ͰͽͿ῿‌‍⁰↏Ⰰ⿯、퟿豈﷏ﷰ�𐀀󯿽: <http://a.example/> .\nAdd {\n<http://a.example/s> <http://a.example/p> AZazÀÖØöø˿ͰͽͿ῿‌‍⁰↏Ⰰ⿯、퟿豈﷏ﷰ�𐀀󯿽:o .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `prefix_with_PN_CHARS_BASE_character_boundaries__reverted` (PositiveEvaluationTest, `turtle/prefix_with_PN_CHARS_BASE_character_boundaries.rev.ldpatch`). -/
theorem t_prefix_with_PN_CHARS_BASE_character_boundaries__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix AZazÀÖØöø˿ͰͽͿ῿‌‍⁰↏Ⰰ⿯、퟿豈﷏ﷰ�𐀀󯿽: <http://a.example/> .\nDelete {\n<http://a.example/s> <http://a.example/p> AZazÀÖØöø˿ͰͽͿ῿‌‍⁰↏Ⰰ⿯、퟿豈﷏ﷰ�𐀀󯿽:o .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `prefix_with_non_leading_extras` (PositiveEvaluationTest, `turtle/prefix_with_non_leading_extras.ldpatch`). -/
theorem t_prefix_with_non_leading_extras : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix a·̀ͯ‿.⁀: <http://a.example/>.\nAdd {\na·̀ͯ‿.⁀:s <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `prefix_with_non_leading_extras__reverted` (PositiveEvaluationTest, `turtle/prefix_with_non_leading_extras.rev.ldpatch`). -/
theorem t_prefix_with_non_leading_extras__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix a·̀ͯ‿.⁀: <http://a.example/>.\nDelete {\na·̀ͯ‿.⁀:s <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `prefixed_IRI_object` (PositiveEvaluationTest, `turtle/prefixed_IRI_object.ldpatch`). -/
theorem t_prefixed_IRI_object : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nAdd {\n<http://a.example/s> <http://a.example/p> p:o .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `prefixed_IRI_object__reverted` (PositiveEvaluationTest, `turtle/prefixed_IRI_object.rev.ldpatch`). -/
theorem t_prefixed_IRI_object__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nDelete {\n<http://a.example/s> <http://a.example/p> p:o .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `prefixed_IRI_predicate` (PositiveEvaluationTest, `turtle/prefixed_IRI_predicate.ldpatch`). -/
theorem t_prefixed_IRI_predicate : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nAdd {\n<http://a.example/s> p:p <http://a.example/o> .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `prefixed_IRI_predicate__reverted` (PositiveEvaluationTest, `turtle/prefixed_IRI_predicate.rev.ldpatch`). -/
theorem t_prefixed_IRI_predicate__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nDelete {\n<http://a.example/s> p:p <http://a.example/o> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `prefixed_name_datatype` (PositiveEvaluationTest, `turtle/prefixed_name_datatype.ldpatch`). -/
theorem t_prefixed_name_datatype : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .\nAdd {\n<http://a.example/s> <http://a.example/p> \"1\"^^xsd:integer .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `prefixed_name_datatype__reverted` (PositiveEvaluationTest, `turtle/prefixed_name_datatype.rev.ldpatch`). -/
theorem t_prefixed_name_datatype__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .\nDelete {\n<http://a.example/s> <http://a.example/p> \"1\"^^xsd:integer .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `repeated_semis_at_end` (PositiveEvaluationTest, `turtle/repeated_semis_at_end.ldpatch`). -/
theorem t_repeated_semis_at_end : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p1> <http://a.example/o1>;; <http://a.example/p2> <http://a.example/o2> .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p1> <http://a.example/o1> .\n<http://a.example/s> <http://a.example/p2> <http://a.example/o2> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `repeated_semis_at_end__reverted` (PositiveEvaluationTest, `turtle/repeated_semis_at_end.rev.ldpatch`). -/
theorem t_repeated_semis_at_end__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p1> <http://a.example/o1> .\n<http://a.example/s> <http://a.example/p2> <http://a.example/o2> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p1> <http://a.example/o1>;; <http://a.example/p2> <http://a.example/o2> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `repeated_semis_not_at_end` (PositiveEvaluationTest, `turtle/repeated_semis_not_at_end.ldpatch`). -/
theorem t_repeated_semis_not_at_end : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p1> <http://a.example/o1>;; .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p1> <http://a.example/o1> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `repeated_semis_not_at_end__reverted` (PositiveEvaluationTest, `turtle/repeated_semis_not_at_end.rev.ldpatch`). -/
theorem t_repeated_semis_not_at_end__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p1> <http://a.example/o1> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p1> <http://a.example/o1>;; .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `reserved_escaped_localName` (PositiveEvaluationTest, `turtle/reserved_escaped_localName.ldpatch`). -/
theorem t_reserved_escaped_localName : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nAdd {\np:\\_\\~\\.\\-\\!\\$\\&\\'\\(\\)\\*\\+\\,\\;\\=\\/\\?\\#\\@\\%00 <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://a.example/_~.-!$&'()*+,;=/?#@%00> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `reserved_escaped_localName__reverted` (PositiveEvaluationTest, `turtle/reserved_escaped_localName.rev.ldpatch`). -/
theorem t_reserved_escaped_localName__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/_~.-!$&'()*+,;=/?#@%00> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nDelete {\np:\\_\\~\\.\\-\\!\\$\\&\\'\\(\\)\\*\\+\\,\\;\\=\\/\\?\\#\\@\\%00 <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `sole_blankNodePropertyList` (PositiveEvaluationTest, `turtle/sole_blankNodePropertyList.ldpatch`). -/
theorem t_sole_blankNodePropertyList : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n[ <http://a.example/p> <http://a.example/o> ] .\n} .\n")
    (cps! "_:b1 <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "b1"))] = true := by decide +kernel

/- Test `turtle-eval-bad-01` (NegativeEvaluationTest, `turtle/turtle-eval-bad-01.ldpatch`) disagrees with the translation: CODE 200 false. See the coverage file. -/

/- Test `turtle-eval-bad-02` (NegativeEvaluationTest, `turtle/turtle-eval-bad-02.ldpatch`) disagrees with the translation: CODE 200 false. See the coverage file. -/

/- Test `turtle-eval-bad-03` (NegativeEvaluationTest, `turtle/turtle-eval-bad-03.ldpatch`) disagrees with the translation: CODE 200 false. See the coverage file. -/

/-- `turtle-eval-struct-01` (PositiveEvaluationTest, `turtle/turtle-eval-struct-01.ldpatch`). -/
theorem t_turtle_eval_struct_01 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> .\n} .\n")
    (cps! "<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-eval-struct-01__reverted` (PositiveEvaluationTest, `turtle/turtle-eval-struct-01.rev.ldpatch`). -/
theorem t_turtle_eval_struct_01__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p> <http://www.w3.org/2013/TurtleTests/o> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-eval-struct-02` (PositiveEvaluationTest, `turtle/turtle-eval-struct-02.ldpatch`). -/
theorem t_turtle_eval_struct_02 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://www.w3.org/2013/TurtleTests/s> \n      <http://www.w3.org/2013/TurtleTests/p1> <http://www.w3.org/2013/TurtleTests/o1> ;\n      <http://www.w3.org/2013/TurtleTests/p2> <http://www.w3.org/2013/TurtleTests/o2> ; \n      .\n} .\n")
    (cps! "<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p1> <http://www.w3.org/2013/TurtleTests/o1> .\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p2> <http://www.w3.org/2013/TurtleTests/o2> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-eval-struct-02__reverted` (PositiveEvaluationTest, `turtle/turtle-eval-struct-02.rev.ldpatch`). -/
theorem t_turtle_eval_struct_02__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p1> <http://www.w3.org/2013/TurtleTests/o1> .\n<http://www.w3.org/2013/TurtleTests/s> <http://www.w3.org/2013/TurtleTests/p2> <http://www.w3.org/2013/TurtleTests/o2> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://www.w3.org/2013/TurtleTests/s> \n      <http://www.w3.org/2013/TurtleTests/p1> <http://www.w3.org/2013/TurtleTests/o1> ;\n      <http://www.w3.org/2013/TurtleTests/p2> <http://www.w3.org/2013/TurtleTests/o2> ; \n      .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-01` (PositiveEvaluationTest, `turtle/turtle-subm-01.ldpatch`). -/
theorem t_turtle_subm_01 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <#> .\nAdd {\n[] :x :y .\n} .\n")
    (cps! "_:genid1 <http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl#x> <http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl#y> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "genid1"))] = true := by decide +kernel

/-- `turtle-subm-02` (PositiveEvaluationTest, `turtle/turtle-subm-02.ldpatch`). -/
theorem t_turtle_subm_02 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix :  <http://example.org/base1#> .\n@prefix a: <http://example.org/base2#> .\n@prefix b: <http://example.org/base3#> .\nAdd {\n:a :b :c .\na:a a:b a:c .\n:a a:a b:a .\n} .\n")
    (cps! "<http://example.org/base1#a> <http://example.org/base1#b> <http://example.org/base1#c> .\n<http://example.org/base2#a> <http://example.org/base2#b> <http://example.org/base2#c> .\n<http://example.org/base1#a> <http://example.org/base2#a> <http://example.org/base3#a> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-02__reverted` (PositiveEvaluationTest, `turtle/turtle-subm-02.rev.ldpatch`). -/
theorem t_turtle_subm_02__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/base1#a> <http://example.org/base1#b> <http://example.org/base1#c> .\n<http://example.org/base2#a> <http://example.org/base2#b> <http://example.org/base2#c> .\n<http://example.org/base1#a> <http://example.org/base2#a> <http://example.org/base3#a> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix :  <http://example.org/base1#> .\n@prefix a: <http://example.org/base2#> .\n@prefix b: <http://example.org/base3#> .\nDelete {\n:a :b :c .\na:a a:b a:c .\n:a a:a b:a .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-03` (PositiveEvaluationTest, `turtle/turtle-subm-03.ldpatch`). -/
theorem t_turtle_subm_03 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/base#> .\nAdd {\n:a :b :c,\n      :d,\n      :e .\n} .\n")
    (cps! "<http://example.org/base#a> <http://example.org/base#b> <http://example.org/base#c> .\n<http://example.org/base#a> <http://example.org/base#b> <http://example.org/base#d> .\n<http://example.org/base#a> <http://example.org/base#b> <http://example.org/base#e> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-03__reverted` (PositiveEvaluationTest, `turtle/turtle-subm-03.rev.ldpatch`). -/
theorem t_turtle_subm_03__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/base#a> <http://example.org/base#b> <http://example.org/base#c> .\n<http://example.org/base#a> <http://example.org/base#b> <http://example.org/base#d> .\n<http://example.org/base#a> <http://example.org/base#b> <http://example.org/base#e> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/base#> .\nDelete {\n:a :b :c,\n      :d,\n      :e .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-04` (PositiveEvaluationTest, `turtle/turtle-subm-04.ldpatch`). -/
theorem t_turtle_subm_04 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/base#> .\nAdd {\n:a :b :c ;\n   :d :e ;\n   :f :g .\n} .\n")
    (cps! "<http://example.org/base#a> <http://example.org/base#b> <http://example.org/base#c> .\n<http://example.org/base#a> <http://example.org/base#d> <http://example.org/base#e> .\n<http://example.org/base#a> <http://example.org/base#f> <http://example.org/base#g> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-04__reverted` (PositiveEvaluationTest, `turtle/turtle-subm-04.rev.ldpatch`). -/
theorem t_turtle_subm_04__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/base#a> <http://example.org/base#b> <http://example.org/base#c> .\n<http://example.org/base#a> <http://example.org/base#d> <http://example.org/base#e> .\n<http://example.org/base#a> <http://example.org/base#f> <http://example.org/base#g> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/base#> .\nDelete {\n:a :b :c ;\n   :d :e ;\n   :f :g .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-05` (PositiveEvaluationTest, `turtle/turtle-subm-05.ldpatch`). -/
theorem t_turtle_subm_05 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/base#> .\nAdd {\n[] :a :b .\n:c :d [] .\n} .\n")
    (cps! "_:genid1 <http://example.org/base#a> <http://example.org/base#b> .\n<http://example.org/base#c> <http://example.org/base#d> _:genid2 .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "genid1")), (.fresh 1, .orig (cps! "genid2"))] = true := by decide +kernel

/-- `turtle-subm-06` (PositiveEvaluationTest, `turtle/turtle-subm-06.ldpatch`). -/
theorem t_turtle_subm_06 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/base#> .\nAdd {\n[ :a :b ] :c :d .\n:e :f [ :g :h ] .\n} .\n")
    (cps! "_:genid1 <http://example.org/base#a> <http://example.org/base#b> .\n_:genid1 <http://example.org/base#c> <http://example.org/base#d> .\n_:genid2 <http://example.org/base#g> <http://example.org/base#h> .\n<http://example.org/base#e> <http://example.org/base#f> _:genid2 .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "genid1")), (.fresh 1, .orig (cps! "genid2"))] = true := by decide +kernel

/-- `turtle-subm-07` (PositiveEvaluationTest, `turtle/turtle-subm-07.ldpatch`). -/
theorem t_turtle_subm_07 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/base#> .\nAdd {\n:a a :b .\n} .\n")
    (cps! "<http://example.org/base#a> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/base#b> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-07__reverted` (PositiveEvaluationTest, `turtle/turtle-subm-07.rev.ldpatch`). -/
theorem t_turtle_subm_07__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/base#a> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/base#b> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/base#> .\nDelete {\n:a a :b .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-08` (PositiveEvaluationTest, `turtle/turtle-subm-08.ldpatch`). -/
theorem t_turtle_subm_08 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/stuff/1.0/> .\nAdd {\n:a :b ( \"apple\" \"banana\" ) .\n\n} .\n")
    (cps! "_:genid1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> \"banana\" .\n_:genid1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> .\n_:genid2 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> \"apple\" .\n_:genid2 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> _:genid1 .\n<http://example.org/stuff/1.0/a> <http://example.org/stuff/1.0/b> _:genid2 .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "genid2")), (.fresh 1, .orig (cps! "genid1"))] = true := by decide +kernel

/-- `turtle-subm-09` (PositiveEvaluationTest, `turtle/turtle-subm-09.ldpatch`). -/
theorem t_turtle_subm_09 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/stuff/1.0/> .\nAdd {\n:a :b ( ) .\n\n} .\n")
    (cps! "<http://example.org/stuff/1.0/a> <http://example.org/stuff/1.0/b> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-09__reverted` (PositiveEvaluationTest, `turtle/turtle-subm-09.rev.ldpatch`). -/
theorem t_turtle_subm_09__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/stuff/1.0/a> <http://example.org/stuff/1.0/b> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/stuff/1.0/> .\nDelete {\n:a :b ( ) .\n\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-10` (PositiveEvaluationTest, `turtle/turtle-subm-10.ldpatch`). -/
theorem t_turtle_subm_10 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix owl: <http://www.w3.org/2002/07/owl#> .\nAdd {\n\n\n_:hasParent a owl:ObjectProperty .\n\n[] a owl:Restriction ;\n  owl:onProperty _:hasParent ;\n  owl:maxCardinality 2 .\n} .\n")
    (cps! "_:hasParent <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#ObjectProperty> .\n_:genid1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Restriction> .\n_:genid1 <http://www.w3.org/2002/07/owl#onProperty> _:hasParent .\n_:genid1 <http://www.w3.org/2002/07/owl#maxCardinality> \"2\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "hasParent")), (.fresh 1, .orig (cps! "genid1"))] = true := by decide +kernel

/-- `turtle-subm-11` (PositiveEvaluationTest, `turtle/turtle-subm-11.ldpatch`). -/
theorem t_turtle_subm_11 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://example.org/res1> <http://example.org/prop1> 000000 .\n<http://example.org/res2> <http://example.org/prop2> 0 .\n<http://example.org/res3> <http://example.org/prop3> 000001 .\n<http://example.org/res4> <http://example.org/prop4> 2 .\n<http://example.org/res5> <http://example.org/prop5> 4 .\n} .\n")
    (cps! "<http://example.org/res1> <http://example.org/prop1> \"000000\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/res2> <http://example.org/prop2> \"0\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/res3> <http://example.org/prop3> \"000001\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/res4> <http://example.org/prop4> \"2\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/res5> <http://example.org/prop5> \"4\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-11__reverted` (PositiveEvaluationTest, `turtle/turtle-subm-11.rev.ldpatch`). -/
theorem t_turtle_subm_11__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/res1> <http://example.org/prop1> \"000000\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/res2> <http://example.org/prop2> \"0\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/res3> <http://example.org/prop3> \"000001\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/res4> <http://example.org/prop4> \"2\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/res5> <http://example.org/prop5> \"4\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://example.org/res1> <http://example.org/prop1> 000000 .\n<http://example.org/res2> <http://example.org/prop2> 0 .\n<http://example.org/res3> <http://example.org/prop3> 000001 .\n<http://example.org/res4> <http://example.org/prop4> 2 .\n<http://example.org/res5> <http://example.org/prop5> 4 .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-12` (PositiveEvaluationTest, `turtle/turtle-subm-12.ldpatch`). -/
theorem t_turtle_subm_12 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix ex1: <http://example.org/ex1#> .\n@prefix ex-2: <http://example.org/ex2#> .\n@prefix ex3_: <http://example.org/ex3#> .\n@prefix ex4-: <http://example.org/ex4#> .\nAdd {\n\nex1:foo-bar ex1:foo_bar \"a\" .\nex-2:foo-bar ex-2:foo_bar \"b\" .\nex3_:foo-bar ex3_:foo_bar \"c\" .\nex4-:foo-bar ex4-:foo_bar \"d\" .\n} .\n")
    (cps! "<http://example.org/ex1#foo-bar> <http://example.org/ex1#foo_bar> \"a\" .\n<http://example.org/ex2#foo-bar> <http://example.org/ex2#foo_bar> \"b\" .\n<http://example.org/ex3#foo-bar> <http://example.org/ex3#foo_bar> \"c\" .\n<http://example.org/ex4#foo-bar> <http://example.org/ex4#foo_bar> \"d\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-12__reverted` (PositiveEvaluationTest, `turtle/turtle-subm-12.rev.ldpatch`). -/
theorem t_turtle_subm_12__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/ex1#foo-bar> <http://example.org/ex1#foo_bar> \"a\" .\n<http://example.org/ex2#foo-bar> <http://example.org/ex2#foo_bar> \"b\" .\n<http://example.org/ex3#foo-bar> <http://example.org/ex3#foo_bar> \"c\" .\n<http://example.org/ex4#foo-bar> <http://example.org/ex4#foo_bar> \"d\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix ex1: <http://example.org/ex1#> .\n@prefix ex-2: <http://example.org/ex2#> .\n@prefix ex3_: <http://example.org/ex3#> .\n@prefix ex4-: <http://example.org/ex4#> .\nDelete {\n\nex1:foo-bar ex1:foo_bar \"a\" .\nex-2:foo-bar ex-2:foo_bar \"b\" .\nex3_:foo-bar ex3_:foo_bar \"c\" .\nex4-:foo-bar ex4-:foo_bar \"d\" .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-13` (PositiveEvaluationTest, `turtle/turtle-subm-13.ldpatch`). -/
theorem t_turtle_subm_13 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .\n@prefix ex:  <http://example.org/ex#> .\n@prefix :    <http://example.org/myprop#> .\nAdd {\n\n\nex:foo rdf:_1 \"1\" .\nex:foo rdf:_2 \"2\" .\nex:foo :_abc \"def\" .\nex:foo :_345 \"678\" .\n} .\n")
    (cps! "<http://example.org/ex#foo> <http://www.w3.org/1999/02/22-rdf-syntax-ns#_1> \"1\" .\n<http://example.org/ex#foo> <http://www.w3.org/1999/02/22-rdf-syntax-ns#_2> \"2\" .\n<http://example.org/ex#foo> <http://example.org/myprop#_abc> \"def\" .\n<http://example.org/ex#foo> <http://example.org/myprop#_345> \"678\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-13__reverted` (PositiveEvaluationTest, `turtle/turtle-subm-13.rev.ldpatch`). -/
theorem t_turtle_subm_13__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/ex#foo> <http://www.w3.org/1999/02/22-rdf-syntax-ns#_1> \"1\" .\n<http://example.org/ex#foo> <http://www.w3.org/1999/02/22-rdf-syntax-ns#_2> \"2\" .\n<http://example.org/ex#foo> <http://example.org/myprop#_abc> \"def\" .\n<http://example.org/ex#foo> <http://example.org/myprop#_345> \"678\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .\n@prefix ex:  <http://example.org/ex#> .\n@prefix :    <http://example.org/myprop#> .\nDelete {\n\n\nex:foo rdf:_1 \"1\" .\nex:foo rdf:_2 \"2\" .\nex:foo :_abc \"def\" .\nex:foo :_345 \"678\" .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-14` (PositiveEvaluationTest, `turtle/turtle-subm-14.ldpatch`). -/
theorem t_turtle_subm_14 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix :    <http://example.org/ron> .\nAdd {\n\n[] : [] .\n\n: : : .\n\n} .\n")
    (cps! "_:genid1 <http://example.org/ron> _:genid2 .\n<http://example.org/ron> <http://example.org/ron> <http://example.org/ron> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "genid1")), (.fresh 1, .orig (cps! "genid2"))] = true := by decide +kernel

/-- `turtle-subm-15` (PositiveEvaluationTest, `turtle/turtle-subm-15.ldpatch`). -/
theorem t_turtle_subm_15 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix :  <http://example.org/ex#> .\nAdd {\n:a :b \"\"\"a long\n\tliteral\nwith\nnewlines\"\"\" .\n} .\n")
    (cps! "<http://example.org/ex#a> <http://example.org/ex#b> \"a long\\n\\tliteral\\nwith\\nnewlines\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-15__reverted` (PositiveEvaluationTest, `turtle/turtle-subm-15.rev.ldpatch`). -/
theorem t_turtle_subm_15__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/ex#a> <http://example.org/ex#b> \"a long\\n\\tliteral\\nwith\\nnewlines\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix :  <http://example.org/ex#> .\nDelete {\n:a :b \"\"\"a long\n\tliteral\nwith\nnewlines\"\"\" .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-16` (PositiveEvaluationTest, `turtle/turtle-subm-16.ldpatch`). -/
theorem t_turtle_subm_16 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/foo#> .\nAdd {\n\n\n\n\n\n\n:a :b \"\"\"\\nthis \\ris a \\U00012451long\\t\nliteral\\uABCD\n\"\"\" .\n\n:d :e \"\"\"\\tThis \\uABCDis\\r \\U00012451another\\n\none\n\"\"\" .\n} .\n")
    (cps! "<http://example.org/foo#a> <http://example.org/foo#b> \"\\nthis \\ris a \\U00012451long\\t\\nliteral\\uABCD\\n\" .\n<http://example.org/foo#d> <http://example.org/foo#e> \"\\tThis \\uABCDis\\r \\U00012451another\\n\\none\\n\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-16__reverted` (PositiveEvaluationTest, `turtle/turtle-subm-16.rev.ldpatch`). -/
theorem t_turtle_subm_16__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/foo#a> <http://example.org/foo#b> \"\\nthis \\ris a \\U00012451long\\t\\nliteral\\uABCD\\n\" .\n<http://example.org/foo#d> <http://example.org/foo#e> \"\\tThis \\uABCDis\\r \\U00012451another\\n\\none\\n\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/foo#> .\nDelete {\n\n\n\n\n\n\n:a :b \"\"\"\\nthis \\ris a \\U00012451long\\t\nliteral\\uABCD\n\"\"\" .\n\n:d :e \"\"\"\\tThis \\uABCDis\\r \\U00012451another\\n\none\n\"\"\" .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-17` (PositiveEvaluationTest, `turtle/turtle-subm-17.ldpatch`). -/
theorem t_turtle_subm_17 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/#> .\nAdd {\n\n:a :b  1.0 .\n\n} .\n")
    (cps! "<http://example.org/#a> <http://example.org/#b> \"1.0\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-17__reverted` (PositiveEvaluationTest, `turtle/turtle-subm-17.rev.ldpatch`). -/
theorem t_turtle_subm_17__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/#a> <http://example.org/#b> \"1.0\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/#> .\nDelete {\n\n:a :b  1.0 .\n\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-18` (PositiveEvaluationTest, `turtle/turtle-subm-18.ldpatch`). -/
theorem t_turtle_subm_18 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/#> .\nAdd {\n\n:a :b \"\" .\n\n:c :d \"\"\"\"\"\" .\n\n} .\n")
    (cps! "<http://example.org/#a> <http://example.org/#b> \"\" .\n<http://example.org/#c> <http://example.org/#d> \"\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-18__reverted` (PositiveEvaluationTest, `turtle/turtle-subm-18.rev.ldpatch`). -/
theorem t_turtle_subm_18__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/#a> <http://example.org/#b> \"\" .\n<http://example.org/#c> <http://example.org/#d> \"\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/#> .\nDelete {\n\n:a :b \"\" .\n\n:c :d \"\"\"\"\"\" .\n\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-19` (PositiveEvaluationTest, `turtle/turtle-subm-19.ldpatch`). -/
theorem t_turtle_subm_19 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org#> .\nAdd {\n:a :b 1.0 .\n:c :d 1 .\n:e :f 1.0e0 .\n} .\n")
    (cps! "<http://example.org#a> <http://example.org#b> \"1.0\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org#c> <http://example.org#d> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org#e> <http://example.org#f> \"1.0e0\"^^<http://www.w3.org/2001/XMLSchema#double> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-19__reverted` (PositiveEvaluationTest, `turtle/turtle-subm-19.rev.ldpatch`). -/
theorem t_turtle_subm_19__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org#a> <http://example.org#b> \"1.0\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org#c> <http://example.org#d> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org#e> <http://example.org#f> \"1.0e0\"^^<http://www.w3.org/2001/XMLSchema#double> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org#> .\nDelete {\n:a :b 1.0 .\n:c :d 1 .\n:e :f 1.0e0 .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-20` (PositiveEvaluationTest, `turtle/turtle-subm-20.ldpatch`). -/
theorem t_turtle_subm_20 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org#> .\nAdd {\n:a :b -1.0 .\n:c :d -1 .\n:e :f -1.0e0 .\n} .\n")
    (cps! "<http://example.org#a> <http://example.org#b> \"-1.0\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org#c> <http://example.org#d> \"-1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org#e> <http://example.org#f> \"-1.0e0\"^^<http://www.w3.org/2001/XMLSchema#double> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-20__reverted` (PositiveEvaluationTest, `turtle/turtle-subm-20.rev.ldpatch`). -/
theorem t_turtle_subm_20__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org#a> <http://example.org#b> \"-1.0\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org#c> <http://example.org#d> \"-1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org#e> <http://example.org#f> \"-1.0e0\"^^<http://www.w3.org/2001/XMLSchema#double> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org#> .\nDelete {\n:a :b -1.0 .\n:c :d -1 .\n:e :f -1.0e0 .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-21` (PositiveEvaluationTest, `turtle/turtle-subm-21.ldpatch`). -/
theorem t_turtle_subm_21 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix :  <http://example.org/ex#> .\nAdd {\n:a :b \"\"\"John said: \"Hello World!\\\"\"\"\" .\n} .\n")
    (cps! "<http://example.org/ex#a> <http://example.org/ex#b> \"John said: \\\"Hello World!\\\"\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-21__reverted` (PositiveEvaluationTest, `turtle/turtle-subm-21.rev.ldpatch`). -/
theorem t_turtle_subm_21__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/ex#a> <http://example.org/ex#b> \"John said: \\\"Hello World!\\\"\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix :  <http://example.org/ex#> .\nDelete {\n:a :b \"\"\"John said: \"Hello World!\\\"\"\"\" .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-22` (PositiveEvaluationTest, `turtle/turtle-subm-22.ldpatch`). -/
theorem t_turtle_subm_22 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org#> .\nAdd {\n:a :b true .\n:c :d false .\n} .\n")
    (cps! "<http://example.org#a> <http://example.org#b> \"true\"^^<http://www.w3.org/2001/XMLSchema#boolean> .\n<http://example.org#c> <http://example.org#d> \"false\"^^<http://www.w3.org/2001/XMLSchema#boolean> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-22__reverted` (PositiveEvaluationTest, `turtle/turtle-subm-22.rev.ldpatch`). -/
theorem t_turtle_subm_22__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org#a> <http://example.org#b> \"true\"^^<http://www.w3.org/2001/XMLSchema#boolean> .\n<http://example.org#c> <http://example.org#d> \"false\"^^<http://www.w3.org/2001/XMLSchema#boolean> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org#> .\nDelete {\n:a :b true .\n:c :d false .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-23` (PositiveEvaluationTest, `turtle/turtle-subm-23.ldpatch`). -/
theorem t_turtle_subm_23 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/#> .\nAdd {\n:a :b :c . :d   :e       :f         .\n:g :h      :i,       :j . \n:k :l :m ;    :n :o ;    :p :q . } .\n")
    (cps! "<http://example.org/#a> <http://example.org/#b> <http://example.org/#c> .\n<http://example.org/#d> <http://example.org/#e> <http://example.org/#f> .\n<http://example.org/#g> <http://example.org/#h> <http://example.org/#i> .\n<http://example.org/#g> <http://example.org/#h> <http://example.org/#j> .\n<http://example.org/#k> <http://example.org/#l> <http://example.org/#m> .\n<http://example.org/#k> <http://example.org/#n> <http://example.org/#o> .\n<http://example.org/#k> <http://example.org/#p> <http://example.org/#q> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-23__reverted` (PositiveEvaluationTest, `turtle/turtle-subm-23.rev.ldpatch`). -/
theorem t_turtle_subm_23__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/#a> <http://example.org/#b> <http://example.org/#c> .\n<http://example.org/#d> <http://example.org/#e> <http://example.org/#f> .\n<http://example.org/#g> <http://example.org/#h> <http://example.org/#i> .\n<http://example.org/#g> <http://example.org/#h> <http://example.org/#j> .\n<http://example.org/#k> <http://example.org/#l> <http://example.org/#m> .\n<http://example.org/#k> <http://example.org/#n> <http://example.org/#o> .\n<http://example.org/#k> <http://example.org/#p> <http://example.org/#q> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/#> .\nDelete {\n:a :b :c . :d   :e       :f         .\n:g :h      :i,       :j . \n:k :l :m ;    :n :o ;    :p :q . } .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-24` (PositiveEvaluationTest, `turtle/turtle-subm-24.ldpatch`). -/
theorem t_turtle_subm_24 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/#> .\nAdd {\n:a :b :c .\n} .\n")
    (cps! "<http://example.org/#a> <http://example.org/#b> <http://example.org/#c> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-24__reverted` (PositiveEvaluationTest, `turtle/turtle-subm-24.rev.ldpatch`). -/
theorem t_turtle_subm_24__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/#a> <http://example.org/#b> <http://example.org/#c> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/#> .\nDelete {\n:a :b :c .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-25` (PositiveEvaluationTest, `turtle/turtle-subm-25.ldpatch`). -/
theorem t_turtle_subm_25 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix foo: <http://example.org/foo#>  .\n@prefix foo: <http://example.org/bar#>  .\nAdd {\n\nfoo:blah foo:blah foo:blah .\n\n} .\n")
    (cps! "<http://example.org/bar#blah> <http://example.org/bar#blah> <http://example.org/bar#blah> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-25__reverted` (PositiveEvaluationTest, `turtle/turtle-subm-25.rev.ldpatch`). -/
theorem t_turtle_subm_25__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/bar#blah> <http://example.org/bar#blah> <http://example.org/bar#blah> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix foo: <http://example.org/foo#>  .\n@prefix foo: <http://example.org/bar#>  .\nDelete {\n\nfoo:blah foo:blah foo:blah .\n\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-26` (PositiveEvaluationTest, `turtle/turtle-subm-26.ldpatch`). -/
theorem t_turtle_subm_26 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://example.org/foo> <http://example.org/bar> \"2.345\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"1\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"1.0\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"1.\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"1.000000000\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.3\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.234000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.2340000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.23400000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.234000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.2340000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.23400000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.234000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.2340000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.23400000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.234000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.2340000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.23400000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.234000000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.2340000000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.23400000000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"1.2345678901234567890123457890\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n} .\n")
    (cps! "<http://example.org/foo> <http://example.org/bar> \"2.345\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"1\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"1.0\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"1.\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"1.000000000\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.3\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.234000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.2340000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.23400000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.234000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.2340000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.23400000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.234000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.2340000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.23400000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.234000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.2340000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.23400000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.234000000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.2340000000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.23400000000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"1.2345678901234567890123457890\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `turtle-subm-26__reverted` (PositiveEvaluationTest, `turtle/turtle-subm-26.rev.ldpatch`). -/
theorem t_turtle_subm_26__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/foo> <http://example.org/bar> \"2.345\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"1\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"1.0\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"1.\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"1.000000000\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.3\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.234000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.2340000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.23400000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.234000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.2340000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.23400000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.234000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.2340000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.23400000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.234000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.2340000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.23400000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.234000000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.2340000000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.23400000000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"1.2345678901234567890123457890\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://example.org/foo> <http://example.org/bar> \"2.345\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"1\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"1.0\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"1.\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"1.000000000\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.3\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.234000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.2340000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.23400000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.234000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.2340000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.23400000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.234000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.2340000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.23400000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.234000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.2340000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.23400000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.234000000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.2340000000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"2.23400000000000000000005\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/foo> <http://example.org/bar> \"1.2345678901234567890123457890\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `two_LITERAL_LONG2s` (PositiveEvaluationTest, `turtle/two_LITERAL_LONG2s.ldpatch`). -/
theorem t_two_LITERAL_LONG2s : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix :  <http://example.org/ex#> .\nAdd {\n:a :b \"\"\"first long literal\"\"\" .\n:c :d \"\"\"second long literal\"\"\" .\n} .\n")
    (cps! "<http://example.org/ex#a> <http://example.org/ex#b> \"first long literal\" .\n<http://example.org/ex#c> <http://example.org/ex#d> \"second long literal\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `two_LITERAL_LONG2s__reverted` (PositiveEvaluationTest, `turtle/two_LITERAL_LONG2s.rev.ldpatch`). -/
theorem t_two_LITERAL_LONG2s__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/ex#a> <http://example.org/ex#b> \"first long literal\" .\n<http://example.org/ex#c> <http://example.org/ex#d> \"second long literal\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix :  <http://example.org/ex#> .\nDelete {\n:a :b \"\"\"first long literal\"\"\" .\n:c :d \"\"\"second long literal\"\"\" .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `underscore_in_localName` (PositiveEvaluationTest, `turtle/underscore_in_localName.ldpatch`). -/
theorem t_underscore_in_localName : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nAdd {\np:s_ <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://a.example/s_> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `underscore_in_localName__reverted` (PositiveEvaluationTest, `turtle/underscore_in_localName.rev.ldpatch`). -/
theorem t_underscore_in_localName__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s_> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nDelete {\np:s_ <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

end Owl2Verify.SemWeb.Full.LdPatch.TestSuite
