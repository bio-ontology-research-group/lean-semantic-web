import Owl2Verify.SemWeb.Full.ActivityStreams.Model
/-!
# Test suite documents (https://github.com/w3c/activitystreams/tree/master/test)

The 20 documents of `test/fail` ("documents that are known bad") and the 25 documents
`simple0001.json` to `simple0025.json` (accepted documents), converted mechanically. For
`bad-character-set.json` the raw bytes are kept as well (the file is not UTF-8; its JSON value was
read as Latin-1).
-/
namespace Owl2Verify.SemWeb.Full.ActivityStreams

/-- A test document: name, verdict of the suite (`true` = accepted), raw bytes if kept, value. -/
structure TestDoc where
  name : String
  suitePass : Bool
  bytes : Option (List Nat)
  doc : Json

/-- fail/array-at-top.json -/
def t_array_at_top : TestDoc := { name := "fail/array-at-top.json", suitePass := false, bytes := none, doc := .arr [.obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("name", .str "A simple note"), ("type", .str "Note"), ("id", .str "http://www.test.example/notes/1"), ("content", .str "Now is the time for all good people")], .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("name", .str "A simple note"), ("type", .str "Note"), ("id", .str "http://www.test.example/notes/2"), ("content", .str "Lorem ipsum")]] }

/-- fail/bad-character-set.json -/
def t_bad_character_set : TestDoc := { name := "fail/bad-character-set.json", suitePass := false, bytes := some [123, 10, 32, 32, 34, 64, 99, 111, 110, 116, 101, 120, 116, 34, 58, 32, 34, 104, 116, 116, 112, 58, 47, 47, 119, 119, 119, 46, 119, 51, 46, 111, 114, 103, 47, 110, 115, 47, 97, 99, 116, 105, 118, 105, 116, 121, 115, 116, 114, 101, 97, 109, 115, 34, 44, 10, 32, 32, 34, 116, 121, 112, 101, 34, 58, 32, 34, 78, 111, 116, 101, 34, 44, 10, 32, 32, 34, 110, 97, 109, 101, 34, 58, 32, 34, 65, 114, 116, 105, 107, 111, 108, 111, 32, 85, 110, 117, 34, 44, 10, 32, 32, 34, 99, 111, 110, 116, 101, 110, 116, 77, 97, 112, 34, 58, 32, 123, 10, 32, 32, 32, 32, 34, 101, 111, 34, 58, 32, 34, 198, 105, 117, 106, 32, 104, 111, 109, 111, 106, 32, 101, 115, 116, 97, 115, 32, 100, 101, 110, 97, 115, 107, 101, 32, 108, 105, 98, 101, 114, 97, 106, 32, 107, 97, 106, 32, 101, 103, 97, 108, 97, 106, 32, 108, 97, 253, 32, 100, 105, 103, 110, 111, 32, 107, 97, 106, 32, 114, 97, 106, 116, 111, 106, 46, 32, 73, 108, 105, 32, 112, 111, 115, 101, 100, 97, 115, 32, 114, 97, 99, 105, 111, 110, 32, 107, 97, 106, 32, 107, 111, 110, 115, 99, 105, 101, 110, 99, 111, 110, 44, 32, 107, 97, 106, 32, 100, 101, 118, 117, 115, 32, 107, 111, 110, 100, 117, 116, 105, 32, 117, 110, 117, 32, 97, 108, 32, 97, 108, 105, 97, 32, 101, 110, 32, 115, 112, 105, 114, 105, 116, 111, 32, 100, 101, 32, 102, 114, 97, 116, 101, 99, 111, 46, 34, 10, 32, 32, 125, 10, 125, 10], doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("type", .str "Note"), ("name", .str "Artikolo Unu"), ("contentMap", .obj [("eo", .str "Æiuj homoj estas denaske liberaj kaj egalaj laý digno kaj rajtoj. Ili posedas racion kaj konsciencon, kaj devus konduti unu al alia en spirito de frateco.")])] }

/-- fail/collection-with-non-page-first.json -/
def t_collection_with_non_page_first : TestDoc := { name := "fail/collection-with-non-page-first.json", suitePass := false, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("name", .str "Sally's recent activities"), ("type", .str "Collection"), ("id", .str "http://example.org/foo"), ("totalItems", .num ⟨10, 0⟩), ("first", .obj [("type", .str "Create"), ("actor", .str "http://www.test.example/sally"), ("object", .str "http://example.org/foo")])] }

/-- fail/content-map-with-invalid-language-tag.json -/
def t_content_map_with_invalid_language_tag : TestDoc := { name := "fail/content-map-with-invalid-language-tag.json", suitePass := false, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("type", .str "Note"), ("name", .str "The forbidden note"), ("id", .str "http://example.com/note/1"), ("contentMap", .obj [("de-419-DE", .str "This language tag is invalid per RFC 5646.")])] }

/-- fail/name-as-namemap.json -/
def t_name_as_namemap : TestDoc := { name := "fail/name-as-namemap.json", suitePass := false, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("type", .str "Object"), ("nameMap", .str "This is the title")] }

/-- fail/namemap-as-name.json -/
def t_namemap_as_name : TestDoc := { name := "fail/namemap-as-name.json", suitePass := false, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("type", .str "Object"), ("name", .obj [("en", .str "This is the title"), ("fr", .str "C'est le titre"), ("sp", .str "Este es el titulo")])] }

/-- fail/number-as-actor.json -/
def t_number_as_actor : TestDoc := { name := "fail/number-as-actor.json", suitePass := false, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("name", .str "Sally offered the Foo object"), ("type", .str "Offer"), ("actor", .num ⟨90, 0⟩), ("object", .str "http://example.org/foo")] }

/-- fail/number-as-content.json -/
def t_number_as_content : TestDoc := { name := "fail/number-as-content.json", suitePass := false, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("name", .str "A simple note"), ("type", .str "Note"), ("id", .str "http://example.com/note/1"), ("content", .num ⟨42, 0⟩)] }

/-- fail/number-as-context.json -/
def t_number_as_context : TestDoc := { name := "fail/number-as-context.json", suitePass := false, bytes := none, doc := .obj [("@context", .num ⟨3, 0⟩)] }

/-- fail/number-as-id.json -/
def t_number_as_id : TestDoc := { name := "fail/number-as-id.json", suitePass := false, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("name", .str "A simple note"), ("type", .str "Note"), ("id", .num ⟨4, 0⟩)] }

/-- fail/number-as-name.json -/
def t_number_as_name : TestDoc := { name := "fail/number-as-name.json", suitePass := false, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("name", .num ⟨1, 0⟩), ("type", .str "Note"), ("id", .str "http://example.com/note/1")] }

/-- fail/number-as-object.json -/
def t_number_as_object : TestDoc := { name := "fail/number-as-object.json", suitePass := false, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("name", .str "Sally offered the Foo object"), ("type", .str "Offer"), ("actor", .str "http://example.org/person/sally"), ("object", .num ⟨23, 0⟩)] }

/-- fail/number-as-type.json -/
def t_number_as_type : TestDoc := { name := "fail/number-as-type.json", suitePass := false, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("name", .str "A simple note"), ("type", .num ⟨16, 0⟩), ("id", .str "http://example.com/16/1")] }

/-- fail/number-at-top.json -/
def t_number_at_top : TestDoc := { name := "fail/number-at-top.json", suitePass := false, bytes := none, doc := .num ⟨42, 0⟩ }

/-- fail/ordered-collection-with-items.json -/
def t_ordered_collection_with_items : TestDoc := { name := "fail/ordered-collection-with-items.json", suitePass := false, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("name", .str "Object history"), ("type", .str "OrderedCollection"), ("totalItems", .num ⟨2, 0⟩), ("items", .arr [.obj [("type", .str "Create"), ("actor", .str "http://www.test.example/sally"), ("object", .str "http://example.org/foo")], .obj [("type", .str "Like"), ("actor", .str "http://www.test.example/joe"), ("object", .str "http://example.org/foo")]])] }

/-- fail/ordered-collection-with-non-page-first.json -/
def t_ordered_collection_with_non_page_first : TestDoc := { name := "fail/ordered-collection-with-non-page-first.json", suitePass := false, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("name", .str "Sally's recent activities"), ("type", .str "OrderedCollection"), ("id", .str "http://example.org/foo"), ("totalItems", .num ⟨10, 0⟩), ("first", .obj [("type", .str "Offer"), ("actor", .str "http://www.test.example/sally"), ("object", .str "http://example.org/foo")])] }

/-- fail/other-context.json -/
def t_other_context : TestDoc := { name := "fail/other-context.json", suitePass := false, bytes := none, doc := .obj [("@context", .str "http://schema.org"), ("@type", .str "Person"), ("name", .str "Fakename Q. Madeup"), ("follows", .obj [("@type", .str "Person"), ("name", .str "Ersatz W. Alias")])] }

/-- fail/relative-uri-for-url.json -/
def t_relative_uri_for_url : TestDoc := { name := "fail/relative-uri-for-url.json", suitePass := false, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("name", .str "Sally's avatar"), ("type", .str "Image"), ("id", .str "http://example.com/images/1"), ("url", .str "images/sally.jpg")] }

/-- fail/string-at-top.json -/
def t_string_at_top : TestDoc := { name := "fail/string-at-top.json", suitePass := false, bytes := none, doc := .str "Now is the time for all good people" }

/-- fail/unordered-collection-with-ordered-items.json -/
def t_unordered_collection_with_ordered_items : TestDoc := { name := "fail/unordered-collection-with-ordered-items.json", suitePass := false, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("name", .str "Object history"), ("type", .str "Collection"), ("totalItems", .num ⟨2, 0⟩), ("orderedItems", .arr [.obj [("type", .str "Create"), ("actor", .str "http://www.test.example/sally"), ("object", .str "http://example.org/foo")], .obj [("type", .str "Like"), ("actor", .str "http://www.test.example/joe"), ("object", .str "http://example.org/foo")]])] }

/-- simple0001.json -/
def t_simple0001 : TestDoc := { name := "simple0001.json", suitePass := true, bytes := none, doc := .obj [] }

/-- simple0002.json -/
def t_simple0002 : TestDoc := { name := "simple0002.json", suitePass := true, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams")] }

/-- simple0003.json -/
def t_simple0003 : TestDoc := { name := "simple0003.json", suitePass := true, bytes := none, doc := .obj [("id", .str "http://example.org/foo")] }

/-- simple0004.json -/
def t_simple0004 : TestDoc := { name := "simple0004.json", suitePass := true, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("id", .str "http://example.org/foo")] }

/-- simple0005.json -/
def t_simple0005 : TestDoc := { name := "simple0005.json", suitePass := true, bytes := none, doc := .obj [("@context", .arr [.str "http://www.w3.org/ns/activitystreams"])] }

/-- simple0006.json -/
def t_simple0006 : TestDoc := { name := "simple0006.json", suitePass := true, bytes := none, doc := .obj [("@context", .arr [.obj [], .str "http://www.w3.org/ns/activitystreams"])] }

/-- simple0007.json -/
def t_simple0007 : TestDoc := { name := "simple0007.json", suitePass := true, bytes := none, doc := .obj [("@context", .arr [.str "http://www.w3.org/ns/activitystreams", .obj []])] }

/-- simple0008.json -/
def t_simple0008 : TestDoc := { name := "simple0008.json", suitePass := true, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("id", .str "http://example.org/foo"), ("type", .str "Note")] }

/-- simple0009.json -/
def t_simple0009 : TestDoc := { name := "simple0009.json", suitePass := true, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("id", .str "http://example.org/foo"), ("type", .arr [.str "Note", .str "Event"])] }

/-- simple0010.json -/
def t_simple0010 : TestDoc := { name := "simple0010.json", suitePass := true, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("id", .str "http://example.org/foo"), ("type", .str "Note"), ("name", .str "Plain < Text & Name")] }

/-- simple0011.json -/
def t_simple0011 : TestDoc := { name := "simple0011.json", suitePass := true, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("id", .str "http://example.org/foo"), ("type", .str "Note"), ("name", .obj [("en", .str "Plain < Text & Name")])] }

/-- simple0012.json -/
def t_simple0012 : TestDoc := { name := "simple0012.json", suitePass := true, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("id", .str "http://example.org/foo"), ("type", .str "Note"), ("name", .obj [("en", .str "Plain < Text & Name"), ("fr", .str "French Translation of the Plain < Test & Name")])] }

/-- simple0013.json -/
def t_simple0013 : TestDoc := { name := "simple0013.json", suitePass := true, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams#"), ("id", .str "http://example.org/some/id"), ("type", .str "Note"), ("content", .str "This is a simple note"), ("updated", .str "2015-12-12T12:34:56Z")] }

/-- simple0014.json -/
def t_simple0014 : TestDoc := { name := "simple0014.json", suitePass := true, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams#"), ("id", .str "http://example.org/some/id"), ("type", .str "Note"), ("content", .str "<i>This is a simple note with markup</i>"), ("updated", .str "2015-12-12T12:34:56Z")] }

/-- simple0015.json -/
def t_simple0015 : TestDoc := { name := "simple0015.json", suitePass := true, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams#"), ("id", .str "http://example.org/some/id"), ("type", .str "Note"), ("mediaType", .str "text/markdown"), ("content", .str "*This is a simple note with markdown*"), ("updated", .str "2015-12-12T12:34:56Z")] }

/-- simple0016.json -/
def t_simple0016 : TestDoc := { name := "simple0016.json", suitePass := true, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams#"), ("type", .str "Like"), ("actor", .str "http://example.org/sally"), ("object", .str "http://example.org/notes/1")] }

/-- simple0017.json -/
def t_simple0017 : TestDoc := { name := "simple0017.json", suitePass := true, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams#"), ("type", .str "Like"), ("actor", .obj [("type", .str "Person"), ("id", .str "http://example.org/sally"), ("name", .str "Sally")]), ("object", .str "http://example.org/notes/1")] }

/-- simple0018.json -/
def t_simple0018 : TestDoc := { name := "simple0018.json", suitePass := true, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams#"), ("type", .str "Like"), ("actor", .obj [("type", .str "Person"), ("id", .str "http://example.org/sally"), ("name", .str "Sally")]), ("object", .obj [("id", .str "http://example.org/notes/1"), ("type", .str "Note"), ("content", .str "This is a note")])] }

/-- simple0019.json -/
def t_simple0019 : TestDoc := { name := "simple0019.json", suitePass := true, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams#"), ("type", .str "Like"), ("actor", .obj [("type", .str "Person"), ("id", .str "http://example.org/sally"), ("name", .str "Sally")]), ("object", .obj [("id", .str "http://example.org/notes/1"), ("type", .str "Note"), ("content", .str "This is a note"), ("url", .str "http://example.org/notes/1")])] }

/-- simple0020.json -/
def t_simple0020 : TestDoc := { name := "simple0020.json", suitePass := true, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams#"), ("type", .str "Like"), ("actor", .obj [("type", .str "Person"), ("id", .str "http://example.org/sally"), ("name", .str "Sally")]), ("object", .obj [("id", .str "http://example.org/notes/1"), ("type", .str "Note"), ("content", .str "This is a note"), ("url", .obj [("type", .str "Link"), ("href", .str "http://example.org/notes/1"), ("mediaType", .str "text/html")])])] }

/-- simple0021.json -/
def t_simple0021 : TestDoc := { name := "simple0021.json", suitePass := true, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams#"), ("type", .str "Like"), ("actor", .obj [("type", .str "Person"), ("id", .str "http://example.org/sally"), ("name", .str "Sally")]), ("object", .obj [("id", .str "http://example.org/notes/1"), ("type", .str "Note"), ("content", .str "This is a note"), ("url", .arr [.obj [("type", .str "Link"), ("href", .str "http://example.org/notes/1"), ("mediaType", .str "text/html")]])])] }

/-- simple0022.json -/
def t_simple0022 : TestDoc := { name := "simple0022.json", suitePass := true, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams#"), ("type", .str "Like"), ("actor", .obj [("type", .str "Person"), ("id", .str "http://example.org/sally"), ("name", .str "Sally")]), ("object", .obj [("id", .str "http://example.org/notes/1"), ("type", .str "Note"), ("content", .str "This is a note"), ("url", .arr [.obj [("type", .str "Link"), ("href", .str "http://example.org/notes/1"), ("hreflang", .str "en"), ("mediaType", .str "text/html")], .obj [("type", .str "Link"), ("href", .str "http://example.org/notes/es/1"), ("hreflang", .str "es"), ("mediaType", .str "text/html")]])])] }

/-- simple0023.json -/
def t_simple0023 : TestDoc := { name := "simple0023.json", suitePass := true, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams#"), ("type", .str "Undo"), ("actor", .obj [("type", .str "Person"), ("id", .str "http://example.org/sally"), ("name", .str "Sally")]), ("object", .obj [("type", .str "Like"), ("actor", .obj [("type", .str "Person"), ("id", .str "http://example.org/sally"), ("name", .str "Sally")]), ("object", .obj [("id", .str "http://example.org/notes/1"), ("type", .str "Note"), ("content", .str "This is a note"), ("url", .arr [.obj [("type", .str "Link"), ("href", .str "http://example.org/notes/1"), ("mediaType", .str "text/html")]])])])] }

/-- simple0024.json -/
def t_simple0024 : TestDoc := { name := "simple0024.json", suitePass := true, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("updated", .str "2015-12-12T12:34Z")] }

/-- simple0025.json -/
def t_simple0025 : TestDoc := { name := "simple0025.json", suitePass := true, bytes := none, doc := .obj [("@context", .str "http://www.w3.org/ns/activitystreams"), ("published", .str "2015-12-12T12:34Z")] }

/-- All test documents. -/
def testDocs : List TestDoc := [t_array_at_top, t_bad_character_set, t_collection_with_non_page_first, t_content_map_with_invalid_language_tag, t_name_as_namemap, t_namemap_as_name, t_number_as_actor, t_number_as_content, t_number_as_context, t_number_as_id, t_number_as_name, t_number_as_object, t_number_as_type, t_number_at_top, t_ordered_collection_with_items, t_ordered_collection_with_non_page_first, t_other_context, t_relative_uri_for_url, t_string_at_top, t_unordered_collection_with_ordered_items, t_simple0001, t_simple0002, t_simple0003, t_simple0004, t_simple0005, t_simple0006, t_simple0007, t_simple0008, t_simple0009, t_simple0010, t_simple0011, t_simple0012, t_simple0013, t_simple0014, t_simple0015, t_simple0016, t_simple0017, t_simple0018, t_simple0019, t_simple0020, t_simple0021, t_simple0022, t_simple0023, t_simple0024, t_simple0025]


end Owl2Verify.SemWeb.Full.ActivityStreams
