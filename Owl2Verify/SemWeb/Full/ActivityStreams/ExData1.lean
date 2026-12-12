import Owl2Verify.SemWeb.Full.ActivityStreams.Model
/-!
# Core examples 1 to 32 and the errata versions of Core Examples 2 and 29

Converted mechanically from the saved HTML of the Recommendations (the `<pre>` block of each
numbered example, parsed as JSON with key order and number literals kept) and from the code blocks
of the errata page. Numbers are decimals `⟨mantissa, exponent⟩`.
-/
namespace Owl2Verify.SemWeb.Full.ActivityStreams


/-- Core Example 1. -/
def coreEx1 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "A note"), ("type", .str "Note"), ("content", .str "My dog has fleas.")]

/-- Core Example 2. -/
def coreEx2 : Json :=
  .obj [("@context", .obj [("@vocab", .str "https://www.w3.org/ns/activitystreams"), ("ext", .str "https://canine-extension.example/terms/"), ("@language", .str "en")]), ("summary", .str "A note"), ("type", .str "Note"), ("content", .str "My dog has fleas."), ("ext:nose", .num ⟨0, 0⟩), ("ext:smell", .str "terrible")]

/-- Core Example 3. -/
def coreEx3 : Json :=
  .obj [("@context", .arr [.str "https://www.w3.org/ns/activitystreams", .obj [("css", .str "http://www.w3.org/ns/oa#styledBy")]]), ("summary", .str "A note"), ("type", .str "Note"), ("content", .str "My dog has fleas."), ("css", .str "http://www.csszengarden.com/217/217.css?v=8may2013")]

/-- Core Example 4. -/
def coreEx4 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Martin created an image"), ("type", .str "Create"), ("actor", .str "http://www.test.example/martin"), ("object", .str "http://example.org/foo.jpg")]

/-- Core Example 5. -/
def coreEx5 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Martin added an article to his blog"), ("type", .str "Add"), ("published", .str "2015-02-10T15:04:55Z"), ("actor", .obj [("type", .str "Person"), ("id", .str "http://www.test.example/martin"), ("name", .str "Martin Smith"), ("url", .str "http://example.org/martin"), ("image", .obj [("type", .str "Link"), ("href", .str "http://example.org/martin/image.jpg"), ("mediaType", .str "image/jpeg")])]), ("object", .obj [("id", .str "http://www.test.example/blog/abc123/xyz"), ("type", .str "Article"), ("url", .str "http://example.org/blog/2011/02/entry"), ("name", .str "Why I love Activity Streams")]), ("target", .obj [("id", .str "http://example.org/blog/"), ("type", .str "OrderedCollection"), ("name", .str "Martin's Blog")])]

/-- Core Example 6. -/
def coreEx6 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Martin's recent activities"), ("type", .str "Collection"), ("totalItems", .num ⟨1, 0⟩), ("items", .arr [.obj [("type", .str "Add"), ("published", .str "2011-02-10T15:04:55Z"), ("generator", .str "http://example.org/activities-app"), ("nameMap", .obj [("en", .str "Martin added a new image to his album."), ("ga", .str "Martin phost le fisean nua a albam.")]), ("actor", .obj [("type", .str "Person"), ("id", .str "http://www.test.example/martin"), ("name", .str "Martin Smith"), ("url", .str "http://example.org/martin"), ("image", .obj [("type", .str "Link"), ("href", .str "http://example.org/martin/image"), ("mediaType", .str "image/jpeg"), ("width", .num ⟨250, 0⟩), ("height", .num ⟨250, 0⟩)])]), ("object", .obj [("name", .str "My fluffy cat"), ("type", .str "Image"), ("id", .str "http://example.org/album/máiréad.jpg"), ("preview", .obj [("type", .str "Link"), ("href", .str "http://example.org/album/máiréad.jpg"), ("mediaType", .str "image/jpeg")]), ("url", .arr [.obj [("type", .str "Link"), ("href", .str "http://example.org/album/máiréad.jpg"), ("mediaType", .str "image/jpeg")], .obj [("type", .str "Link"), ("href", .str "http://example.org/album/máiréad.png"), ("mediaType", .str "image/png")]])]), ("target", .obj [("type", .str "Collection"), ("id", .str "http://example.org/album/"), ("nameMap", .obj [("en", .str "Martin's Photo Album"), ("ga", .str "Grianghraif Mairtin")]), ("image", .obj [("type", .str "Link"), ("href", .str "http://example.org/album/thumbnail.jpg"), ("mediaType", .str "image/jpeg")])])]])]

/-- Core Example 7. -/
def coreEx7 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("id", .str "http://example.org/foo"), ("type", .str "Note"), ("name", .str "My favourite stew recipe"), ("attributedTo", .obj [("id", .str "http://joe.website.example/"), ("type", .str "Person"), ("name", .str "Joe Smith")]), ("published", .str "2014-08-21T12:34:56Z")]

/-- Core Example 8. -/
def coreEx8 : Json :=
  .obj [("@context", .arr [.str "https://www.w3.org/ns/activitystreams", .obj [("gr", .str "http://purl.org/goodrelations/v1#")]]), ("type", .arr [.str "Place", .str "gr:Location"]), ("name", .str "Sally's Restaurant"), ("longitude", .num ⟨1234, 2⟩), ("latitude", .num ⟨5678, 2⟩), ("gr:category", .str "restaurants/french_restaurants")]

/-- Core Example 9. -/
def coreEx9 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Note"), ("id", .str "http://example.org/note/123"), ("name", .str "Our Weather Is Fine"), ("content", .str "I feel that the weather is appropriate to our season and location.")]

/-- Core Example 10. -/
def coreEx10 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Note"), ("id", .str "http://example.org/note/124"), ("summary", .str "A note by Sally"), ("content", .str "Everything is OK here.")]

/-- Core Example 11. -/
def coreEx11 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Application"), ("id", .str "http://example.org/application/123"), ("name", .str "Exampletron 3000"), ("image", .str "http://example.org/application/123.png")]

/-- Core Example 12. -/
def coreEx12 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Application"), ("id", .str "http://example.org/application/123"), ("name", .str "Exampletron 3000"), ("image", .obj [("type", .str "Link"), ("href", .str "http://example.org/application/123.png"), ("mediaType", .str "image/png")])]

/-- Core Example 13. -/
def coreEx13 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Application"), ("id", .str "http://example.org/application/123"), ("name", .str "Exampletron 3000"), ("image", .arr [.str "http://example.org/application/abc.gif", .obj [("type", .str "Link"), ("href", .str "http://example.org/application/123.png"), ("mediaType", .str "image/png")]])]

/-- Core Example 14. -/
def coreEx14 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Application"), ("id", .str "http://example.org/application/123"), ("name", .str "Exampletron 3000"), ("image", .arr [.str "http://example.org/application/abc.gif", .obj [("type", .str "Link"), ("href", .str "http://example.org/application/123.png"), ("mediaType", .str "image/png"), ("rel", .str "thumbnail")]])]

/-- Core Example 15. -/
def coreEx15 : Json :=
  .obj [("@context", .arr [.str "https://www.w3.org/ns/activitystreams", .obj [("vcard", .str "http://www.w3.org/2006/vcard/ns#")]]), ("summary", .str "Sally created a note"), ("type", .str "Create"), ("actor", .obj [("type", .arr [.str "Person", .str "vcard:Individual"]), ("id", .str "http://sally.example.org"), ("name", .str "Sally Smith"), ("vcard:given-name", .str "Sally"), ("vcard:family-name", .str "Smith")]), ("object", .obj [("type", .str "Note"), ("content", .str "This is a simple note")])]

/-- Core Example 16. -/
def coreEx16 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Joe liked a note"), ("type", .str "Like"), ("id", .str "http://www.test.example/activity/1"), ("actor", .str "http://example.org/profiles/joe"), ("object", .str "http://example.com/notes/1"), ("published", .str "2014-09-30T12:34:56Z")]

/-- Core Example 17. -/
def coreEx17 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Joe liked a note"), ("type", .arr [.str "Like", .str "http://schema.org/LikeAction"]), ("id", .str "http://www.test.example/activity/1"), ("actor", .str "http://example.org/profiles/joe"), ("object", .str "http://example.com/notes/1"), ("published", .str "2014-09-30T12:34:56Z")]

/-- Core Example 18. -/
def coreEx18 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Object history"), ("type", .str "Collection"), ("totalItems", .num ⟨2, 0⟩), ("items", .arr [.obj [("type", .str "Create"), ("actor", .str "http://www.test.example/sally"), ("object", .str "http://example.org/foo")], .obj [("type", .str "Like"), ("actor", .str "http://www.test.example/joe"), ("object", .str "http://example.org/foo")]])]

/-- Core Example 19. -/
def coreEx19 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Object history"), ("type", .str "OrderedCollection"), ("totalItems", .num ⟨2, 0⟩), ("orderedItems", .arr [.obj [("type", .str "Create"), ("actor", .str "http://www.test.example/sally"), ("object", .str "http://example.org/foo")], .obj [("type", .str "Like"), ("actor", .str "http://www.test.example/joe"), ("object", .str "http://example.org/foo")]])]

/-- Core Example 20. -/
def coreEx20 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally's recent activities"), ("type", .str "Collection"), ("id", .str "http://example.org/foo"), ("totalItems", .num ⟨10, 0⟩), ("first", .obj [("type", .str "CollectionPage"), ("id", .str "http://example.org/foo?page=1"), ("partOf", .str "http://example.org/foo"), ("next", .str "http://example.org/foo?page=2"), ("items", .arr [.obj [("type", .str "Create"), ("actor", .str "http://www.test.example/sally"), ("object", .str "http://example.org/foo")]])])]

/-- Core Example 21. -/
def coreEx21 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Object"), ("name", .str "This is the title")]

/-- Core Example 22. -/
def coreEx22 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Object"), ("nameMap", .obj [("en", .str "This is the title"), ("fr", .str "C'est le titre"), ("es", .str "Este es el título")])]

/-- Core Example 23. -/
def coreEx23 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Object"), ("nameMap", .obj [("und", .str "This is the title")])]

/-- Core Example 24. -/
def coreEx24 : Json :=
  .obj [("@context", .arr [.str "https://www.w3.org/ns/activitystreams", .obj [("@language", .str "en")]]), ("type", .str "Object"), ("name", .str "This is the title")]

/-- Core Example 25. -/
def coreEx25 : Json :=
  .obj [("type", .str "Point"), ("coordinates", .arr [.num ⟨3674, 2⟩, .num ⟨-11977, 2⟩])]

/-- Core Example 26. -/
def coreEx26 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("name", .str "Fresno, California"), ("type", .str "Place"), ("latitude", .num ⟨3674, 2⟩), ("longitude", .num ⟨-11977, 2⟩)]

/-- Core Example 27. -/
def coreEx27 : Json :=
  .obj [("type", .str "Polygon"), ("coordinates", .arr [.arr [.arr [.num ⟨1000, 1⟩, .num ⟨0, 1⟩], .arr [.num ⟨1010, 1⟩, .num ⟨0, 1⟩], .arr [.num ⟨1010, 1⟩, .num ⟨10, 1⟩], .arr [.num ⟨1000, 1⟩, .num ⟨10, 1⟩], .arr [.num ⟨1000, 1⟩, .num ⟨0, 1⟩]]])]

/-- Core Example 28. -/
def coreEx28 : Json :=
  .obj [("@context", .arr [.str "https://www.w3.org/ns/activitystreams", .obj [("gsp", .str "http://www.opengis.net/ont/geosparql")]]), ("summary", .str "A polygon"), ("type", .str "gsp:Geometry"), ("gsp:asWKT", .str "Polygon((100.0, 0.0, 101.0, 0.0, 101.0, 1.0, 100.0, 1.0, 100.0, 0.0))")]

/-- Core Example 29. -/
def coreEx29 : Json :=
  .obj [("@context", .obj [("ex", .str "http://example.org/"), ("term", .obj [("@type", .str "id"), ("@id", .str "ex:term")])]), ("term", .str "ex:Foo")]

/-- Core Example 30. -/
def coreEx30 : Json :=
  .obj [("@context", .arr [.str "https://www.w3.org/ns/activitystreams", .obj [("foo", .str "http://example.org/foo")]]), ("type", .str "Note"), ("content", .str "This is a simple note"), ("foo", .num ⟨123, 0⟩), ("bar", .num ⟨321, 0⟩)]

/-- Core Example 31. -/
def coreEx31 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Note"), ("content", .str "This is a simple note"), ("http://example.org/foo", .num ⟨123, 0⟩), ("bar", .num ⟨321, 0⟩)]

/-- Core Example 32. -/
def coreEx32 : Json :=
  .obj [("@context", .arr [.str "https://www.w3.org/ns/activitystreams", .obj [("oa", .str "http://www.w3.org/ns/oa#"), ("prov", .str "http://www.w3.org/ns/prov#"), ("dcterms", .str "http://purl.org/dc/terms/"), ("dcterms:created", .obj [("@id", .str "dcterms:created"), ("@type", .str "xsd:dateTime")])]]), ("summary", .str "Editing history of a note"), ("type", .str "Collection"), ("items", .arr [.obj [("id", .str "http://example.org/activity/20150101000000"), ("type", .arr [.str "Create", .str "prov:Activity"]), ("actor", .obj [("id", .str "http://example.org/#eric"), ("name", .str "Eric")]), ("summary", .str "Eric wrote a note."), ("object", .obj [("id", .str "http://example.org/entry/20150101000000"), ("type", .arr [.str "Note", .str "prov:Entity"]), ("attributedTo", .str "http://example.org/#eric"), ("content", .str "Remember... all I'm offering is the trooth. Nothing more.")]), ("published", .str "2015-01-01T00:00:00Z")], .obj [("id", .str "http://example.org/activity/20150101000059"), ("type", .arr [.str "Update", .str "prov:Activity", .str "oa:Annotation"]), ("summary", .str "Eric edited a note."), ("dcterms:created", .str "2015-01-01T00:00:59Z"), ("dcterms:creator", .obj [("@id", .str "http://example.org/#eric")]), ("oa:hasBody", .obj [("id", .str "http://example.org/entry/20150101000059"), ("type", .arr [.str "Note", .str "prov:Entity"]), ("content", .str "Remember... all I'm offering is the truth. Nothing more."), ("prov:wasAttributedTo", .obj [("@id", .str "http://example.org/#eric")]), ("prov:wasRevisionOf", .obj [("@id", .str "http://example.org/entry/20150101000000")])]), ("oa:hasTarget", .obj [("@id", .str "http://example.org/entry/20150101000000")]), ("oa:motivatedBy", .obj [("@id", .str "oa:editing")]), ("prov:generated", .obj [("@id", .str "http://example.org/entry/20150101000059")]), ("prov:wasInformedBy", .obj [("@id", .str "http://example.org/activity/20150101000000")])], .obj [("id", .str "http://example.org/activity/20150101010101"), ("type", .arr [.str "Delete", .str "prov:Activity"]), ("actor", .str "http://example.org/#eric"), ("summary", .str "Eric deleted a note."), ("object", .str "http://example.org/entry/20150101000059"), ("published", .str "2015-01-01T01:01:01Z")]])]

/-- Errata version of Core Example 29. -/
def coreEx29e : Json :=
  .obj [("@context", .obj [("ex", .str "http://example.org/"), ("term", .obj [("@type", .str "@id"), ("@id", .str "ex:term")])]), ("term", .str "ex:Foo")]

/-- Errata version of Core Example 2. -/
def coreEx2e : Json :=
  .obj [("@context", .obj [("@vocab", .str "https://www.w3.org/ns/activitystreams#"), ("ext", .str "https://canine-extension.example/terms/"), ("@language", .str "en")]), ("summary", .str "A note"), ("type", .str "Note"), ("content", .str "My dog has fleas."), ("ext:nose", .num ⟨0, 0⟩), ("ext:smell", .str "terrible")]


end Owl2Verify.SemWeb.Full.ActivityStreams
