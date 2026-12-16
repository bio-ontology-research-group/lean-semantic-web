import Owl2Verify.SemWeb.Full.TurtleFamily.Turtle

/-!
# Turtle Appendix A: embedding Turtle in HTML documents (non-normative)

Appendix A and its subsections are marked "This section is non-normative".  Their formal content:
* "Turtle content should be placed in a script tag with the type attribute set to text/turtle";
* A.2 "Each script data block is considered to be it's own Turtle document. @prefix and @base
  declarations in a Turtle data bloc are scoped to that data block and do not effect other data
  blocks."  "The base URI of the encapsulating HTML document provides a "Base URI Embedded in
  Content" per RFC3986 section 5.1.1."  "The HTML lang attribute or XHTML xml:lang attribute have
  no effect on the parsing of the data blocks.";
* A.1 "If the character sequence "]]>" occurs in the document it must be escaped using strings
  escapes (]T>)."

Simplification (stated in the coverage file): finding script elements in an HTML document is
HTML5 tokenisation, which is another specification.  Here a data block is the text between the
literal start tag `<script type="text/turtle">` and the next `</script>`; other spellings of
the start tag (attribute order, quotes, case, further attributes) are not recognised.
-/

namespace Owl2Verify.SemWeb.Full.TurtleFamily.Html

/-- The start tag of a Turtle data block, as written in Examples 28 and 29. -/
def openTag : Text := cps! "<script type=\"text/turtle\">"
/-- The end tag. -/
def closeTag : Text := cps! "</script>"

/-- The text after the first occurrence of `pat`. -/
def findAfter (pat : Text) : Text → Option Text
  | [] => if pat.isEmpty then some [] else none
  | c :: s =>
      match Re.dropPrefix pat (c :: s) with
      | some r => some r
      | none => findAfter pat s

/-- Split at the first occurrence of `pat`: the text before it and the text after it. -/
def splitAt (pat : Text) : Text → Option (Text × Text)
  | [] => none
  | c :: s =>
      match Re.dropPrefix pat (c :: s) with
      | some r => some ([], r)
      | none => (splitAt pat s).map fun p => (c :: p.1, p.2)

/-- The data blocks of the document, in order (fuel: one unit per block; a block consumes at
least the start tag). -/
def scriptBlocksAux : Nat → Text → List Text
  | 0, _ => []
  | n + 1, s =>
      match findAfter openTag s with
      | none => []
      | some r =>
          match splitAt closeTag r with
          | none => []
          | some (body, rest) => body :: scriptBlocksAux n rest

/-- "Turtle content should be placed in a script tag with the type attribute set to
text/turtle". -/
def scriptBlocks (html : Text) : List Text := scriptBlocksAux html.length html

/-- A.2: every data block is its own Turtle document, parsed with the base URI of the HTML
document (`P.initialBase`, RFC 3986 §5.1.1); prefixes and bases do not carry over.  The result
is the list of graphs, one per block (blank nodes of different blocks are different; the
numbering restarts in each block). -/
def parseHtml (P : Params) (html : Text) : Except Err (List (List Triple)) :=
  (scriptBlocks html).mapM (Turtle.parse P)

/-- Appendix A with the HTML tokenisation as an explicit argument (HTML5): `blocks` returns the
text of the `<script type="text/turtle">` data blocks of an HTML document, in order.  Every
block is its own Turtle document with the base URI of the HTML document. -/
def parseHtmlWith (P : Params) (blocks : Text → List Text) (html : Text) :
    Except Err (List (List Triple)) :=
  (blocks html).mapM (Turtle.parse P)

/-- The literal-start-tag finder `scriptBlocks` is one instance of the argument. -/
theorem parseHtml_eq_with (P : Params) (html : Text) :
    parseHtml P html = parseHtmlWith P scriptBlocks html := rfl

/-- "Turtle content should be placed in a script tag with the type attribute set to text/turtle":
the Turtle text `t` is one of the data blocks of the document. -/
def PlacedInScript (blocks : Text → List Text) (html t : Text) : Prop := t ∈ blocks html

/-- A.2: the graphs are those of the blocks, one per block, whatever the tokenisation. -/
theorem parseHtmlWith_blocks (P : Params) (blocks : Text → List Text) (html : Text) :
    parseHtmlWith P blocks html = (blocks html).mapM (Turtle.parse P) := rfl

/-- A.1: the sequence `]]>` does not occur (needed when the block is placed in an XHTML CDATA
section). -/
def xhtmlSafe (block : Text) : Bool :=
  !((List.range block.length).any fun i => (Re.dropPrefix (cps! "]]>") (block.drop i)).isSome)

/-! ## Validation -/

section Validation

/-- Example 28 as an HTML page (the script element of the example, inside a minimal page). -/
def ex28html : Text := cps! "<html><head><title>t</title><script type=\"text/turtle\">" ++
  Turtle.ex28 ++ cps! "</script></head><body lang=\"de\"></body></html>"

/-- Example 28: one data block, nine triples, the same as the bare Turtle text. -/
theorem ex28_html :
    scriptBlocks ex28html = [Turtle.ex28] ∧
    ((parseHtml testParams ex28html).toOption.map fun gs => gs.map List.length) = some [9] := by
  decide +kernel

/-- Example 29 (A.1): CDATA markers inside Turtle comments; one triple. -/
def ex29html : Text := cps! "<script type=\"text/turtle\">\n" ++ Turtle.ex29 ++ cps! "</script>"

theorem ex29_html :
    (parseHtml testParams ex29html).toOption =
      some [[spo! "http://books.example.com/works/45U8QJGZSQKDH8N" "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" "http://purl.org/vocab/frbr/core#Work"]] := by
  decide +kernel

/-- A.2: "@prefix and @base declarations in a Turtle data bloc are scoped to that data block":
a prefix declared in the first block is undefined in the second. -/
theorem prefix_scoped_to_block :
    let h := cps! "<script type=\"text/turtle\">@prefix p: <http://a/> . p:s p:p p:o .</script><p>x</p><script type=\"text/turtle\">p:s p:p p:o2 .</script>"
    (scriptBlocks h).length = 2 ∧
    (match parseHtml testParams h with | .error (.undefinedPrefix _) => true | _ => false) = true := by
  decide +kernel

/-- A.2: relative IRIs in a block are resolved against the HTML document's base. -/
theorem html_base :
    (parseHtml (testParamsBase "http://h.example/dir/page.html")
      (cps! "<script type=\"text/turtle\"><s> <p> <o> .</script>")).toOption =
      some [[spo! "http://h.example/dir/s" "http://h.example/dir/p" "http://h.example/dir/o"]] := by
  decide +kernel

/-- Observation TTL-9: the escape that A.1 prints for "]]>", `]T>`, decodes to
"]T>" (U+0054 is `T`), so a literal escaped that way changes its value; `]]>` is
the escape of "]]>".  With it the block is XHTML-safe and gives the same triple. -/
theorem cdata_escape_typo :
    unescapeString (cps! "\\u005d\\u0054\\u003e") = cps! "]T>" ∧
    unescapeString (cps! "\\u005d\\u005d\\u003e") = cps! "]]>" ∧
    xhtmlSafe (cps! "<http://a/s> <http://a/p> \"x]]>y\" .") = false ∧
    xhtmlSafe (cps! "<http://a/s> <http://a/p> \"x\\u005d\\u005d\\u003ey\" .") = true ∧
    Turtle.run (cps! "<http://a/s> <http://a/p> \"x\\u005d\\u005d\\u003ey\" .") =
      Turtle.run (cps! "<http://a/s> <http://a/p> \"x]]>y\" .") := by
  decide +kernel

end Validation

end Owl2Verify.SemWeb.Full.TurtleFamily.Html
