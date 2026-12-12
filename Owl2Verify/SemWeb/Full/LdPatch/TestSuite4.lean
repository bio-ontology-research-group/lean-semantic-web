import Owl2Verify.SemWeb.Full.LdPatch.TestSuiteBase

/-! LD Patch test suite, manifest `turtle/manifest-ldpatch.ttl` (eval1): one theorem per test (see `TestSuiteBase`). -/

namespace Owl2Verify.SemWeb.Full.LdPatch.TestSuite
open Owl2Verify.SemWeb.Full.LdPatch

/-- `HYPHEN_MINUS_in_localName` (PositiveEvaluationTest, `turtle/HYPHEN_MINUS_in_localName.ldpatch`). -/
theorem t_HYPHEN_MINUS_in_localName : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nAdd {\np:s- <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://a.example/s-> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `HYPHEN_MINUS_in_localName__reverted` (PositiveEvaluationTest, `turtle/HYPHEN_MINUS_in_localName.rev.ldpatch`). -/
theorem t_HYPHEN_MINUS_in_localName__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s-> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/>.\nDelete {\np:s- <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `IRIREF_datatype` (PositiveEvaluationTest, `turtle/IRIREF_datatype.ldpatch`). -/
theorem t_IRIREF_datatype : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `IRIREF_datatype__reverted` (PositiveEvaluationTest, `turtle/IRIREF_datatype.rev.ldpatch`). -/
theorem t_IRIREF_datatype__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `IRI_subject` (PositiveEvaluationTest, `turtle/IRI_subject.ldpatch`). -/
theorem t_IRI_subject : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `IRI_subject__reverted` (PositiveEvaluationTest, `turtle/IRI_subject.rev.ldpatch`). -/
theorem t_IRI_subject__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `IRI_with_all_punctuation` (PositiveEvaluationTest, `turtle/IRI_with_all_punctuation.ldpatch`). -/
theorem t_IRI_with_all_punctuation : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<scheme:!$%25&amp;'()*+,-./0123456789:/@ABCDEFGHIJKLMNOPQRSTUVWXYZ_abcdefghijklmnopqrstuvwxyz~?#> <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<scheme:!$%25&amp;'()*+,-./0123456789:/@ABCDEFGHIJKLMNOPQRSTUVWXYZ_abcdefghijklmnopqrstuvwxyz~?#> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `IRI_with_all_punctuation__reverted` (PositiveEvaluationTest, `turtle/IRI_with_all_punctuation.rev.ldpatch`). -/
theorem t_IRI_with_all_punctuation__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<scheme:!$%25&amp;'()*+,-./0123456789:/@ABCDEFGHIJKLMNOPQRSTUVWXYZ_abcdefghijklmnopqrstuvwxyz~?#> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<scheme:!$%25&amp;'()*+,-./0123456789:/@ABCDEFGHIJKLMNOPQRSTUVWXYZ_abcdefghijklmnopqrstuvwxyz~?#> <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `IRI_with_eight_digit_numeric_escape` (PositiveEvaluationTest, `turtle/IRI_with_eight_digit_numeric_escape.ldpatch`). -/
theorem t_IRI_with_eight_digit_numeric_escape : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/\\U00000073> <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `IRI_with_eight_digit_numeric_escape__reverted` (PositiveEvaluationTest, `turtle/IRI_with_eight_digit_numeric_escape.rev.ldpatch`). -/
theorem t_IRI_with_eight_digit_numeric_escape__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/\\U00000073> <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `IRI_with_four_digit_numeric_escape` (PositiveEvaluationTest, `turtle/IRI_with_four_digit_numeric_escape.ldpatch`). -/
theorem t_IRI_with_four_digit_numeric_escape : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/\\u0073> <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `IRI_with_four_digit_numeric_escape__reverted` (PositiveEvaluationTest, `turtle/IRI_with_four_digit_numeric_escape.rev.ldpatch`). -/
theorem t_IRI_with_four_digit_numeric_escape__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/\\u0073> <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL1` (PositiveEvaluationTest, `turtle/LITERAL1.ldpatch`). -/
theorem t_LITERAL1 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> 'x' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"x\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL1__reverted` (PositiveEvaluationTest, `turtle/LITERAL1.rev.ldpatch`). -/
theorem t_LITERAL1__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"x\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> 'x' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL1_all_controls` (PositiveEvaluationTest, `turtle/LITERAL1_all_controls.ldpatch`). -/
theorem t_LITERAL1_all_controls : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '\x00\x01\x02\x03\x04\x05\x06\x07\x08\t\x0b\x0c\x0e\x0f\x10\x11\x12\x13\x14\x15\x16\x17\x18\x19\x1a\x1b\x1c\x1d\x1e\x1f' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0000\\u0001\\u0002\\u0003\\u0004\\u0005\\u0006\\u0007\\u0008\\t\\u000B\\u000C\\u000E\\u000F\\u0010\\u0011\\u0012\\u0013\\u0014\\u0015\\u0016\\u0017\\u0018\\u0019\\u001A\\u001B\\u001C\\u001D\\u001E\\u001F\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL1_all_controls__reverted` (PositiveEvaluationTest, `turtle/LITERAL1_all_controls.rev.ldpatch`). -/
theorem t_LITERAL1_all_controls__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0000\\u0001\\u0002\\u0003\\u0004\\u0005\\u0006\\u0007\\u0008\\t\\u000B\\u000C\\u000E\\u000F\\u0010\\u0011\\u0012\\u0013\\u0014\\u0015\\u0016\\u0017\\u0018\\u0019\\u001A\\u001B\\u001C\\u001D\\u001E\\u001F\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '\x00\x01\x02\x03\x04\x05\x06\x07\x08\t\x0b\x0c\x0e\x0f\x10\x11\x12\x13\x14\x15\x16\x17\x18\x19\x1a\x1b\x1c\x1d\x1e\x1f' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL1_all_punctuation` (PositiveEvaluationTest, `turtle/LITERAL1_all_punctuation.ldpatch`). -/
theorem t_LITERAL1_all_punctuation : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> ' !\"#$%&():;<=>?@[]^_`{|}~' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \" !\\\"#$%&():;<=>?@[]^_`{|}~\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL1_all_punctuation__reverted` (PositiveEvaluationTest, `turtle/LITERAL1_all_punctuation.rev.ldpatch`). -/
theorem t_LITERAL1_all_punctuation__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \" !\\\"#$%&():;<=>?@[]^_`{|}~\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> ' !\"#$%&():;<=>?@[]^_`{|}~' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL1_ascii_boundaries` (PositiveEvaluationTest, `turtle/LITERAL1_ascii_boundaries.ldpatch`). -/
theorem t_LITERAL1_ascii_boundaries : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '\x00\t\x0b\x0c\x0e&([]\x7f' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0000\\t\\u000B\\u000C\\u000E&([]\\u007F\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL1_ascii_boundaries__reverted` (PositiveEvaluationTest, `turtle/LITERAL1_ascii_boundaries.rev.ldpatch`). -/
theorem t_LITERAL1_ascii_boundaries__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0000\\t\\u000B\\u000C\\u000E&([]\\u007F\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '\x00\t\x0b\x0c\x0e&([]\x7f' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL1_with_UTF8_boundaries` (PositiveEvaluationTest, `turtle/LITERAL1_with_UTF8_boundaries.ldpatch`). -/
theorem t_LITERAL1_with_UTF8_boundaries : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '߿ࠀ࿿က쿿퀀퟿�𐀀𿿽񀀀󿿽􀀀􏿽' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0080\\u07FF\\u0800\\u0FFF\\u1000\\uCFFF\\uD000\\uD7FF\\uE000\\uFFFD\\U00010000\\U0003FFFD\\U00040000\\U000FFFFD\\U00100000\\U0010FFFD\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL1_with_UTF8_boundaries__reverted` (PositiveEvaluationTest, `turtle/LITERAL1_with_UTF8_boundaries.rev.ldpatch`). -/
theorem t_LITERAL1_with_UTF8_boundaries__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0080\\u07FF\\u0800\\u0FFF\\u1000\\uCFFF\\uD000\\uD7FF\\uE000\\uFFFD\\U00010000\\U0003FFFD\\U00040000\\U000FFFFD\\U00100000\\U0010FFFD\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '߿ࠀ࿿က쿿퀀퟿�𐀀𿿽񀀀󿿽􀀀􏿽' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL2` (PositiveEvaluationTest, `turtle/LITERAL2.ldpatch`). -/
theorem t_LITERAL2 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> \"x\" .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"x\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL2__reverted` (PositiveEvaluationTest, `turtle/LITERAL2.rev.ldpatch`). -/
theorem t_LITERAL2__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"x\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> \"x\" .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL2_ascii_boundaries` (PositiveEvaluationTest, `turtle/LITERAL2_ascii_boundaries.ldpatch`). -/
theorem t_LITERAL2_ascii_boundaries : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> \"\x00\t\x0b\x0c\x0e!#[]\x7f\" .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0000\\t\\u000B\\u000C\\u000E!#[]\\u007F\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL2_ascii_boundaries__reverted` (PositiveEvaluationTest, `turtle/LITERAL2_ascii_boundaries.rev.ldpatch`). -/
theorem t_LITERAL2_ascii_boundaries__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0000\\t\\u000B\\u000C\\u000E!#[]\\u007F\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> \"\x00\t\x0b\x0c\x0e!#[]\x7f\" .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL2_with_UTF8_boundaries` (PositiveEvaluationTest, `turtle/LITERAL2_with_UTF8_boundaries.ldpatch`). -/
theorem t_LITERAL2_with_UTF8_boundaries : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> \"߿ࠀ࿿က쿿퀀퟿�𐀀𿿽񀀀󿿽􀀀􏿽\" .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0080\\u07FF\\u0800\\u0FFF\\u1000\\uCFFF\\uD000\\uD7FF\\uE000\\uFFFD\\U00010000\\U0003FFFD\\U00040000\\U000FFFFD\\U00100000\\U0010FFFD\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL2_with_UTF8_boundaries__reverted` (PositiveEvaluationTest, `turtle/LITERAL2_with_UTF8_boundaries.rev.ldpatch`). -/
theorem t_LITERAL2_with_UTF8_boundaries__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0080\\u07FF\\u0800\\u0FFF\\u1000\\uCFFF\\uD000\\uD7FF\\uE000\\uFFFD\\U00010000\\U0003FFFD\\U00040000\\U000FFFFD\\U00100000\\U0010FFFD\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> \"߿ࠀ࿿က쿿퀀퟿�𐀀𿿽񀀀󿿽􀀀􏿽\" .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG1` (PositiveEvaluationTest, `turtle/LITERAL_LONG1.ldpatch`). -/
theorem t_LITERAL_LONG1 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '''x''' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"x\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG1__reverted` (PositiveEvaluationTest, `turtle/LITERAL_LONG1.rev.ldpatch`). -/
theorem t_LITERAL_LONG1__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"x\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '''x''' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG1_ascii_boundaries` (PositiveEvaluationTest, `turtle/LITERAL_LONG1_ascii_boundaries.ldpatch`). -/
theorem t_LITERAL_LONG1_ascii_boundaries : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '\x00&([]\x7f' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0000&([]\\u007F\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG1_ascii_boundaries__reverted` (PositiveEvaluationTest, `turtle/LITERAL_LONG1_ascii_boundaries.rev.ldpatch`). -/
theorem t_LITERAL_LONG1_ascii_boundaries__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0000&([]\\u007F\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '\x00&([]\x7f' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG1_with_1_squote` (PositiveEvaluationTest, `turtle/LITERAL_LONG1_with_1_squote.ldpatch`). -/
theorem t_LITERAL_LONG1_with_1_squote : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '''x'y''' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"x'y\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG1_with_1_squote__reverted` (PositiveEvaluationTest, `turtle/LITERAL_LONG1_with_1_squote.rev.ldpatch`). -/
theorem t_LITERAL_LONG1_with_1_squote__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"x'y\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '''x'y''' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG1_with_2_squotes` (PositiveEvaluationTest, `turtle/LITERAL_LONG1_with_2_squotes.ldpatch`). -/
theorem t_LITERAL_LONG1_with_2_squotes : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '''x''y''' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"x''y\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG1_with_2_squotes__reverted` (PositiveEvaluationTest, `turtle/LITERAL_LONG1_with_2_squotes.rev.ldpatch`). -/
theorem t_LITERAL_LONG1_with_2_squotes__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"x''y\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '''x''y''' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG1_with_UTF8_boundaries` (PositiveEvaluationTest, `turtle/LITERAL_LONG1_with_UTF8_boundaries.ldpatch`). -/
theorem t_LITERAL_LONG1_with_UTF8_boundaries : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '''߿ࠀ࿿က쿿퀀퟿�𐀀𿿽񀀀󿿽􀀀􏿽''' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0080\\u07FF\\u0800\\u0FFF\\u1000\\uCFFF\\uD000\\uD7FF\\uE000\\uFFFD\\U00010000\\U0003FFFD\\U00040000\\U000FFFFD\\U00100000\\U0010FFFD\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG1_with_UTF8_boundaries__reverted` (PositiveEvaluationTest, `turtle/LITERAL_LONG1_with_UTF8_boundaries.rev.ldpatch`). -/
theorem t_LITERAL_LONG1_with_UTF8_boundaries__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0080\\u07FF\\u0800\\u0FFF\\u1000\\uCFFF\\uD000\\uD7FF\\uE000\\uFFFD\\U00010000\\U0003FFFD\\U00040000\\U000FFFFD\\U00100000\\U0010FFFD\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '''߿ࠀ࿿က쿿퀀퟿�𐀀𿿽񀀀󿿽􀀀􏿽''' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG2` (PositiveEvaluationTest, `turtle/LITERAL_LONG2.ldpatch`). -/
theorem t_LITERAL_LONG2 : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> \"\"\"x\"\"\" .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"x\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG2__reverted` (PositiveEvaluationTest, `turtle/LITERAL_LONG2.rev.ldpatch`). -/
theorem t_LITERAL_LONG2__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"x\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> \"\"\"x\"\"\" .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG2_ascii_boundaries` (PositiveEvaluationTest, `turtle/LITERAL_LONG2_ascii_boundaries.ldpatch`). -/
theorem t_LITERAL_LONG2_ascii_boundaries : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> \"\x00!#[]\x7f\" .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0000!#[]\\u007F\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG2_ascii_boundaries__reverted` (PositiveEvaluationTest, `turtle/LITERAL_LONG2_ascii_boundaries.rev.ldpatch`). -/
theorem t_LITERAL_LONG2_ascii_boundaries__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0000!#[]\\u007F\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> \"\x00!#[]\x7f\" .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG2_with_1_squote` (PositiveEvaluationTest, `turtle/LITERAL_LONG2_with_1_squote.ldpatch`). -/
theorem t_LITERAL_LONG2_with_1_squote : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> \"\"\"x\"y\"\"\" .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"x\\\"y\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG2_with_1_squote__reverted` (PositiveEvaluationTest, `turtle/LITERAL_LONG2_with_1_squote.rev.ldpatch`). -/
theorem t_LITERAL_LONG2_with_1_squote__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"x\\\"y\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> \"\"\"x\"y\"\"\" .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG2_with_2_squotes` (PositiveEvaluationTest, `turtle/LITERAL_LONG2_with_2_squotes.ldpatch`). -/
theorem t_LITERAL_LONG2_with_2_squotes : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> \"\"\"x\"\"y\"\"\" .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"x\\\"\\\"y\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG2_with_2_squotes__reverted` (PositiveEvaluationTest, `turtle/LITERAL_LONG2_with_2_squotes.rev.ldpatch`). -/
theorem t_LITERAL_LONG2_with_2_squotes__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"x\\\"\\\"y\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> \"\"\"x\"\"y\"\"\" .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG2_with_REVERSE_SOLIDUS` (PositiveEvaluationTest, `turtle/LITERAL_LONG2_with_REVERSE_SOLIDUS.ldpatch`). -/
theorem t_LITERAL_LONG2_with_REVERSE_SOLIDUS : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/ns#> .\nAdd {\n\n:s :p1 \"\"\"test-\\\\\"\"\" .\n} .\n")
    (cps! "<http://example.org/ns#s> <http://example.org/ns#p1> \"test-\\\\\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG2_with_REVERSE_SOLIDUS__reverted` (PositiveEvaluationTest, `turtle/LITERAL_LONG2_with_REVERSE_SOLIDUS.rev.ldpatch`). -/
theorem t_LITERAL_LONG2_with_REVERSE_SOLIDUS__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/ns#s> <http://example.org/ns#p1> \"test-\\\\\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://example.org/ns#> .\nDelete {\n\n:s :p1 \"\"\"test-\\\\\"\"\" .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG2_with_UTF8_boundaries` (PositiveEvaluationTest, `turtle/LITERAL_LONG2_with_UTF8_boundaries.ldpatch`). -/
theorem t_LITERAL_LONG2_with_UTF8_boundaries : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> \"\"\"߿ࠀ࿿က쿿퀀퟿�𐀀𿿽񀀀󿿽􀀀􏿽\"\"\" .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0080\\u07FF\\u0800\\u0FFF\\u1000\\uCFFF\\uD000\\uD7FF\\uE000\\uFFFD\\U00010000\\U0003FFFD\\U00040000\\U000FFFFD\\U00100000\\U0010FFFD\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `LITERAL_LONG2_with_UTF8_boundaries__reverted` (PositiveEvaluationTest, `turtle/LITERAL_LONG2_with_UTF8_boundaries.rev.ldpatch`). -/
theorem t_LITERAL_LONG2_with_UTF8_boundaries__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0080\\u07FF\\u0800\\u0FFF\\u1000\\uCFFF\\uD000\\uD7FF\\uE000\\uFFFD\\U00010000\\U0003FFFD\\U00040000\\U000FFFFD\\U00100000\\U0010FFFD\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> \"\"\"߿ࠀ࿿က쿿퀀퟿�𐀀𿿽񀀀󿿽􀀀􏿽\"\"\" .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `anonymous_blank_node_object` (PositiveEvaluationTest, `turtle/anonymous_blank_node_object.ldpatch`). -/
theorem t_anonymous_blank_node_object : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> [] .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> _:b1 .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "b1"))] = true := by decide +kernel

/-- `anonymous_blank_node_subject` (PositiveEvaluationTest, `turtle/anonymous_blank_node_subject.ldpatch`). -/
theorem t_anonymous_blank_node_subject : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n[] <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "_:b1 <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "b1"))] = true := by decide +kernel

/-- `bareword_a_predicate` (PositiveEvaluationTest, `turtle/bareword_a_predicate.ldpatch`). -/
theorem t_bareword_a_predicate : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> a <http://a.example/o> .\n} .\n")
    (cps! "<http://a.example/s> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `bareword_a_predicate__reverted` (PositiveEvaluationTest, `turtle/bareword_a_predicate.rev.ldpatch`). -/
theorem t_bareword_a_predicate__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> a <http://a.example/o> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `bareword_decimal` (PositiveEvaluationTest, `turtle/bareword_decimal.ldpatch`). -/
theorem t_bareword_decimal : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> 1.0 .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"1.0\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `bareword_decimal__reverted` (PositiveEvaluationTest, `turtle/bareword_decimal.rev.ldpatch`). -/
theorem t_bareword_decimal__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"1.0\"^^<http://www.w3.org/2001/XMLSchema#decimal> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> 1.0 .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `bareword_double` (PositiveEvaluationTest, `turtle/bareword_double.ldpatch`). -/
theorem t_bareword_double : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> 1E0 .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"1E0\"^^<http://www.w3.org/2001/XMLSchema#double> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `bareword_double__reverted` (PositiveEvaluationTest, `turtle/bareword_double.rev.ldpatch`). -/
theorem t_bareword_double__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"1E0\"^^<http://www.w3.org/2001/XMLSchema#double> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> 1E0 .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `bareword_integer` (PositiveEvaluationTest, `turtle/bareword_integer.ldpatch`). -/
theorem t_bareword_integer : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> 1 .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `bareword_integer__reverted` (PositiveEvaluationTest, `turtle/bareword_integer.rev.ldpatch`). -/
theorem t_bareword_integer__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> 1 .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `blankNodePropertyList_as_object` (PositiveEvaluationTest, `turtle/blankNodePropertyList_as_object.ldpatch`). -/
theorem t_blankNodePropertyList_as_object : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> [ <http://a.example/p2> <http://a.example/o2> ] .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> _:b1 .\n_:b1 <http://a.example/p2> <http://a.example/o2> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "b1"))] = true := by decide +kernel

/-- `blankNodePropertyList_as_subject` (PositiveEvaluationTest, `turtle/blankNodePropertyList_as_subject.ldpatch`). -/
theorem t_blankNodePropertyList_as_subject : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n[ <http://a.example/p> <http://a.example/o> ] <http://a.example/p2> <http://a.example/o2> .\n} .\n")
    (cps! "_:b1 <http://a.example/p> <http://a.example/o> .\n_:b1 <http://a.example/p2> <http://a.example/o2> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "b1"))] = true := by decide +kernel

/-- `blankNodePropertyList_containing_collection` (PositiveEvaluationTest, `turtle/blankNodePropertyList_containing_collection.ldpatch`). -/
theorem t_blankNodePropertyList_containing_collection : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n[ <http://a.example/p1> (1) ] .\n} .\n")
    (cps! "_:b1 <http://a.example/p1> _:el1 .\n_:el1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n_:el1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 1, .orig (cps! "el1")), (.fresh 0, .orig (cps! "b1"))] = true := by decide +kernel

/-- `blankNodePropertyList_with_multiple_triples` (PositiveEvaluationTest, `turtle/blankNodePropertyList_with_multiple_triples.ldpatch`). -/
theorem t_blankNodePropertyList_with_multiple_triples : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n[ <http://a.example/p1> <http://a.example/o1> ; <http://a.example/p2> <http://a.example/o2> ] <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "_:b1 <http://a.example/p1> <http://a.example/o1> .\n_:b1 <http://a.example/p2> <http://a.example/o2> .\n_:b1 <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "b1"))] = true := by decide +kernel

/-- `collection_object` (PositiveEvaluationTest, `turtle/collection_object.ldpatch`). -/
theorem t_collection_object : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> (1) .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> _:el1 .\n_:el1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n_:el1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "el1"))] = true := by decide +kernel

/-- `collection_subject` (PositiveEvaluationTest, `turtle/collection_subject.ldpatch`). -/
theorem t_collection_subject : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n(1) <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "_:el1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n_:el1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> .\n_:el1 <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "el1"))] = true := by decide +kernel

/-- `comment_following_PNAME_NS` (PositiveEvaluationTest, `turtle/comment_following_PNAME_NS.ldpatch`). -/
theorem t_comment_following_PNAME_NS : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/> .\nAdd {\n<http://a.example/s> <http://a.example/p> p:.\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `comment_following_PNAME_NS__reverted` (PositiveEvaluationTest, `turtle/comment_following_PNAME_NS.rev.ldpatch`). -/
theorem t_comment_following_PNAME_NS__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/> .\nDelete {\n<http://a.example/s> <http://a.example/p> p:.\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `comment_following_localName` (PositiveEvaluationTest, `turtle/comment_following_localName.ldpatch`). -/
theorem t_comment_following_localName : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/> .\nAdd {\n<http://a.example/s> <http://a.example/p> p:o.\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `comment_following_localName__reverted` (PositiveEvaluationTest, `turtle/comment_following_localName.rev.ldpatch`). -/
theorem t_comment_following_localName__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix p: <http://a.example/> .\nDelete {\n<http://a.example/s> <http://a.example/p> p:o.\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `default_namespace_IRI` (PositiveEvaluationTest, `turtle/default_namespace_IRI.ldpatch`). -/
theorem t_default_namespace_IRI : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://a.example/>.\nAdd {\n:s <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `default_namespace_IRI__reverted` (PositiveEvaluationTest, `turtle/default_namespace_IRI.rev.ldpatch`). -/
theorem t_default_namespace_IRI__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix : <http://a.example/>.\nDelete {\n:s <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `double_lower_case_e` (PositiveEvaluationTest, `turtle/double_lower_case_e.ldpatch`). -/
theorem t_double_lower_case_e : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> 1e0 .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"1e0\"^^<http://www.w3.org/2001/XMLSchema#double> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `double_lower_case_e__reverted` (PositiveEvaluationTest, `turtle/double_lower_case_e.rev.ldpatch`). -/
theorem t_double_lower_case_e__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"1e0\"^^<http://www.w3.org/2001/XMLSchema#double> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> 1e0 .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `empty_collection` (PositiveEvaluationTest, `turtle/empty_collection.ldpatch`). -/
theorem t_empty_collection : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> () .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `empty_collection__reverted` (PositiveEvaluationTest, `turtle/empty_collection.rev.ldpatch`). -/
theorem t_empty_collection__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> () .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `first` (PositiveEvaluationTest, `turtle/first.ldpatch`). -/
theorem t_first : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> ((1) 2) .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> _:outerEl1 .\n_:outerEl1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> _:innerEl1 .\n_:innerEl1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n_:innerEl1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> .\n_:outerEl1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> _:outerEl2 .\n_:outerEl2 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> \"2\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n_:outerEl2 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "innerEl1")), (.fresh 1, .orig (cps! "outerEl1")), (.fresh 2, .orig (cps! "outerEl2"))] = true := by decide +kernel

/-- `labeled_blank_node_object` (PositiveEvaluationTest, `turtle/labeled_blank_node_object.ldpatch`). -/
theorem t_labeled_blank_node_object : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> _:o .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> _:b1 .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "b1"))] = true := by decide +kernel

/-- `labeled_blank_node_subject` (PositiveEvaluationTest, `turtle/labeled_blank_node_subject.ldpatch`). -/
theorem t_labeled_blank_node_subject : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n_:s <http://a.example/p> <http://a.example/o> .\n} .\n")
    (cps! "_:b1 <http://a.example/p> <http://a.example/o> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "b1"))] = true := by decide +kernel

/-- `labeled_blank_node_with_PN_CHARS_BASE_character_boundaries` (PositiveEvaluationTest, `turtle/labeled_blank_node_with_PN_CHARS_BASE_character_boundaries.ldpatch`). -/
theorem t_labeled_blank_node_with_PN_CHARS_BASE_character_boundaries : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> _:AZazÀÖØöø˿ͰͽͿ῿‌‍⁰↏Ⰰ⿯、퟿豈﷏ﷰ�𐀀󯿽 .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> _:b1 .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "b1"))] = true := by decide +kernel

/-- `labeled_blank_node_with_leading_digit` (PositiveEvaluationTest, `turtle/labeled_blank_node_with_leading_digit.ldpatch`). -/
theorem t_labeled_blank_node_with_leading_digit : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> _:0 .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> _:b1 .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "b1"))] = true := by decide +kernel

/-- `labeled_blank_node_with_leading_underscore` (PositiveEvaluationTest, `turtle/labeled_blank_node_with_leading_underscore.ldpatch`). -/
theorem t_labeled_blank_node_with_leading_underscore : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> _:_ .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> _:b1 .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "b1"))] = true := by decide +kernel

/-- `labeled_blank_node_with_non_leading_extras` (PositiveEvaluationTest, `turtle/labeled_blank_node_with_non_leading_extras.ldpatch`). -/
theorem t_labeled_blank_node_with_non_leading_extras : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> _:a·̀ͯ‿.⁀ .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> _:b1 .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "b1"))] = true := by decide +kernel

/-- `langtagged_LONG` (PositiveEvaluationTest, `turtle/langtagged_LONG.ldpatch`). -/
theorem t_langtagged_LONG : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> \"\"\"chat\"\"\"@en .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"chat\"@en .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `langtagged_LONG__reverted` (PositiveEvaluationTest, `turtle/langtagged_LONG.rev.ldpatch`). -/
theorem t_langtagged_LONG__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"chat\"@en .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> \"\"\"chat\"\"\"@en .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `langtagged_LONG_with_subtag` (PositiveEvaluationTest, `turtle/langtagged_LONG_with_subtag.ldpatch`). -/
theorem t_langtagged_LONG_with_subtag : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix :  <http://example.org/ex#> .\nAdd {\n:a :b \"\"\"Cheers\"\"\"@en-UK .\n} .\n")
    (cps! "<http://example.org/ex#a> <http://example.org/ex#b> \"Cheers\"@en-UK .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `langtagged_LONG_with_subtag__reverted` (PositiveEvaluationTest, `turtle/langtagged_LONG_with_subtag.rev.ldpatch`). -/
theorem t_langtagged_LONG_with_subtag__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/ex#a> <http://example.org/ex#b> \"Cheers\"@en-UK .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "@prefix :  <http://example.org/ex#> .\nDelete {\n:a :b \"\"\"Cheers\"\"\"@en-UK .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `langtagged_non_LONG` (PositiveEvaluationTest, `turtle/langtagged_non_LONG.ldpatch`). -/
theorem t_langtagged_non_LONG : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> \"chat\"@en .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"chat\"@en .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `langtagged_non_LONG__reverted` (PositiveEvaluationTest, `turtle/langtagged_non_LONG.rev.ldpatch`). -/
theorem t_langtagged_non_LONG__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"chat\"@en .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> \"chat\"@en .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `lantag_with_subtag` (PositiveEvaluationTest, `turtle/lantag_with_subtag.ldpatch`). -/
theorem t_lantag_with_subtag : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> \"chat\"@en-us .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"chat\"@en-us .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `lantag_with_subtag__reverted` (PositiveEvaluationTest, `turtle/lantag_with_subtag.rev.ldpatch`). -/
theorem t_lantag_with_subtag__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"chat\"@en-us .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> \"chat\"@en-us .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `last` (PositiveEvaluationTest, `turtle/last.ldpatch`). -/
theorem t_last : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> (1 (2)) .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> _:outerEl1 .\n_:outerEl1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n_:outerEl1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> _:outerEl2 .\n_:outerEl2 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> _:innerEl1 .\n_:innerEl1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> \"2\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n_:innerEl1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> .\n_:outerEl2 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [(.fresh 0, .orig (cps! "innerEl1")), (.fresh 1, .orig (cps! "outerEl1")), (.fresh 2, .orig (cps! "outerEl2"))] = true := by decide +kernel

/-- `literal_false` (PositiveEvaluationTest, `turtle/literal_false.ldpatch`). -/
theorem t_literal_false : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> false .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"false\"^^<http://www.w3.org/2001/XMLSchema#boolean> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_false__reverted` (PositiveEvaluationTest, `turtle/literal_false.rev.ldpatch`). -/
theorem t_literal_false__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"false\"^^<http://www.w3.org/2001/XMLSchema#boolean> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> false .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_true` (PositiveEvaluationTest, `turtle/literal_true.ldpatch`). -/
theorem t_literal_true : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> true .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"true\"^^<http://www.w3.org/2001/XMLSchema#boolean> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_true__reverted` (PositiveEvaluationTest, `turtle/literal_true.rev.ldpatch`). -/
theorem t_literal_true__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"true\"^^<http://www.w3.org/2001/XMLSchema#boolean> .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> true .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_BACKSPACE` (PositiveEvaluationTest, `turtle/literal_with_BACKSPACE.ldpatch`). -/
theorem t_literal_with_BACKSPACE : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '\x08' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0008\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_BACKSPACE__reverted` (PositiveEvaluationTest, `turtle/literal_with_BACKSPACE.rev.ldpatch`). -/
theorem t_literal_with_BACKSPACE__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0008\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '\x08' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_CARRIAGE_RETURN` (PositiveEvaluationTest, `turtle/literal_with_CARRIAGE_RETURN.ldpatch`). -/
theorem t_literal_with_CARRIAGE_RETURN : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '''\r''' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\r\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_CARRIAGE_RETURN__reverted` (PositiveEvaluationTest, `turtle/literal_with_CARRIAGE_RETURN.rev.ldpatch`). -/
theorem t_literal_with_CARRIAGE_RETURN__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\r\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '''\r''' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_CHARACTER_TABULATION` (PositiveEvaluationTest, `turtle/literal_with_CHARACTER_TABULATION.ldpatch`). -/
theorem t_literal_with_CHARACTER_TABULATION : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '\t' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\t\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_CHARACTER_TABULATION__reverted` (PositiveEvaluationTest, `turtle/literal_with_CHARACTER_TABULATION.rev.ldpatch`). -/
theorem t_literal_with_CHARACTER_TABULATION__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\t\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '\t' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_FORM_FEED` (PositiveEvaluationTest, `turtle/literal_with_FORM_FEED.ldpatch`). -/
theorem t_literal_with_FORM_FEED : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '\x0c' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u000C\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_FORM_FEED__reverted` (PositiveEvaluationTest, `turtle/literal_with_FORM_FEED.rev.ldpatch`). -/
theorem t_literal_with_FORM_FEED__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u000C\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '\x0c' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_LINE_FEED` (PositiveEvaluationTest, `turtle/literal_with_LINE_FEED.ldpatch`). -/
theorem t_literal_with_LINE_FEED : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '''\n''' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\n\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_LINE_FEED__reverted` (PositiveEvaluationTest, `turtle/literal_with_LINE_FEED.rev.ldpatch`). -/
theorem t_literal_with_LINE_FEED__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\n\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '''\n''' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_REVERSE_SOLIDUS` (PositiveEvaluationTest, `turtle/literal_with_REVERSE_SOLIDUS.ldpatch`). -/
theorem t_literal_with_REVERSE_SOLIDUS : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '\\\\' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\\\\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_REVERSE_SOLIDUS__reverted` (PositiveEvaluationTest, `turtle/literal_with_REVERSE_SOLIDUS.rev.ldpatch`). -/
theorem t_literal_with_REVERSE_SOLIDUS__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\\\\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '\\\\' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_escaped_BACKSPACE` (PositiveEvaluationTest, `turtle/literal_with_escaped_BACKSPACE.ldpatch`). -/
theorem t_literal_with_escaped_BACKSPACE : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '\\b' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0008\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_escaped_BACKSPACE__reverted` (PositiveEvaluationTest, `turtle/literal_with_escaped_BACKSPACE.rev.ldpatch`). -/
theorem t_literal_with_escaped_BACKSPACE__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u0008\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '\\b' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_escaped_CARRIAGE_RETURN` (PositiveEvaluationTest, `turtle/literal_with_escaped_CARRIAGE_RETURN.ldpatch`). -/
theorem t_literal_with_escaped_CARRIAGE_RETURN : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '\\r' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\r\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_escaped_CARRIAGE_RETURN__reverted` (PositiveEvaluationTest, `turtle/literal_with_escaped_CARRIAGE_RETURN.rev.ldpatch`). -/
theorem t_literal_with_escaped_CARRIAGE_RETURN__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\r\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '\\r' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_escaped_CHARACTER_TABULATION` (PositiveEvaluationTest, `turtle/literal_with_escaped_CHARACTER_TABULATION.ldpatch`). -/
theorem t_literal_with_escaped_CHARACTER_TABULATION : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '\\t' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\t\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_escaped_CHARACTER_TABULATION__reverted` (PositiveEvaluationTest, `turtle/literal_with_escaped_CHARACTER_TABULATION.rev.ldpatch`). -/
theorem t_literal_with_escaped_CHARACTER_TABULATION__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\t\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '\\t' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_escaped_FORM_FEED` (PositiveEvaluationTest, `turtle/literal_with_escaped_FORM_FEED.ldpatch`). -/
theorem t_literal_with_escaped_FORM_FEED : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '\\f' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u000C\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_escaped_FORM_FEED__reverted` (PositiveEvaluationTest, `turtle/literal_with_escaped_FORM_FEED.rev.ldpatch`). -/
theorem t_literal_with_escaped_FORM_FEED__reverted : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\u000C\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Delete {\n<http://a.example/s> <http://a.example/p> '\\f' .\n} .\n")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

/-- `literal_with_escaped_LINE_FEED` (PositiveEvaluationTest, `turtle/literal_with_escaped_LINE_FEED.ldpatch`). -/
theorem t_literal_with_escaped_LINE_FEED : posEval (cps! "http://www.w3.org/2013/TurtleTests/turtle-subm-01.ttl")
    (cps! "<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    (cps! "Add {\n<http://a.example/s> <http://a.example/p> '\\n' .\n} .\n")
    (cps! "<http://a.example/s> <http://a.example/p> \"\\n\" .\n<http://example.org/something> <http://example.org/completely> <http://example.org/different> .\n")
    [] = true := by decide +kernel

end Owl2Verify.SemWeb.Full.LdPatch.TestSuite
