import Owl2Verify.SemWeb.Full.ActivityStreams.Model
/-!
# Vocabulary examples 61 to 120

Converted mechanically from the saved HTML of the Recommendations (the `<pre>` block of each
numbered example, parsed as JSON with key order and number literals kept) and from the code blocks
of the errata page. Numbers are decimals `⟨mantissa, exponent⟩`.
-/
namespace Owl2Verify.SemWeb.Full.ActivityStreams


/-- Vocab Example 61. -/
def vocEx61 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("name", .str "Foo"), ("id", .str "http://example.org/foo")]

/-- Vocab Example 62. -/
def vocEx62 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "A foo"), ("type", .str "http://example.org/Foo")]

/-- Vocab Example 63. -/
def vocEx63 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally offered the Foo object"), ("type", .str "Offer"), ("actor", .str "http://sally.example.org"), ("object", .str "http://example.org/foo")]

/-- Vocab Example 64. -/
def vocEx64 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally offered the Foo object"), ("type", .str "Offer"), ("actor", .obj [("type", .str "Person"), ("id", .str "http://sally.example.org"), ("summary", .str "Sally")]), ("object", .str "http://example.org/foo")]

/-- Vocab Example 65. -/
def vocEx65 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally and Joe offered the Foo object"), ("type", .str "Offer"), ("actor", .arr [.str "http://joe.example.org", .obj [("type", .str "Person"), ("id", .str "http://sally.example.org"), ("name", .str "Sally")]]), ("object", .str "http://example.org/foo")]

/-- Vocab Example 66. -/
def vocEx66 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Note"), ("name", .str "Have you seen my cat?"), ("attachment", .arr [.obj [("type", .str "Image"), ("content", .str "This is what he looks like."), ("url", .str "http://example.org/cat.jpeg")]])]

/-- Vocab Example 67. -/
def vocEx67 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Image"), ("name", .str "My cat taking a nap"), ("url", .str "http://example.org/cat.jpeg"), ("attributedTo", .arr [.obj [("type", .str "Person"), ("name", .str "Sally")]])]

/-- Vocab Example 68. -/
def vocEx68 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Image"), ("name", .str "My cat taking a nap"), ("url", .str "http://example.org/cat.jpeg"), ("attributedTo", .arr [.str "http://joe.example.org", .obj [("type", .str "Person"), ("name", .str "Sally")]])]

/-- Vocab Example 69. -/
def vocEx69 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("name", .str "Holiday announcement"), ("type", .str "Note"), ("content", .str "Thursday will be a company-wide holiday. Enjoy your day off!"), ("audience", .obj [("type", .str "http://example.org/Organization"), ("name", .str "ExampleCo LLC")])]

/-- Vocab Example 70. -/
def vocEx70 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally offered a post to John"), ("type", .str "Offer"), ("actor", .str "http://sally.example.org"), ("object", .str "http://example.org/posts/1"), ("target", .str "http://john.example.org"), ("bcc", .arr [.str "http://joe.example.org"])]

/-- Vocab Example 71. -/
def vocEx71 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally offered a post to John"), ("type", .str "Offer"), ("actor", .str "http://sally.example.org"), ("object", .str "http://example.org/posts/1"), ("target", .str "http://john.example.org"), ("bto", .arr [.str "http://joe.example.org"])]

/-- Vocab Example 72. -/
def vocEx72 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally offered a post to John"), ("type", .str "Offer"), ("actor", .str "http://sally.example.org"), ("object", .str "http://example.org/posts/1"), ("target", .str "http://john.example.org"), ("cc", .arr [.str "http://joe.example.org"])]

/-- Vocab Example 73. -/
def vocEx73 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Activities in context 1"), ("type", .str "Collection"), ("items", .arr [.obj [("type", .str "Offer"), ("actor", .str "http://sally.example.org"), ("object", .str "http://example.org/posts/1"), ("target", .str "http://john.example.org"), ("context", .str "http://example.org/contexts/1")], .obj [("type", .str "Like"), ("actor", .str "http://joe.example.org"), ("object", .str "http://example.org/posts/2"), ("context", .str "http://example.org/contexts/1")]])]

/-- Vocab Example 74. -/
def vocEx74 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally's blog posts"), ("type", .str "Collection"), ("totalItems", .num ⟨3, 0⟩), ("current", .str "http://example.org/collection"), ("items", .arr [.str "http://example.org/posts/1", .str "http://example.org/posts/2", .str "http://example.org/posts/3"])]

/-- Vocab Example 75. -/
def vocEx75 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally's blog posts"), ("type", .str "Collection"), ("totalItems", .num ⟨3, 0⟩), ("current", .obj [("type", .str "Link"), ("summary", .str "Most Recent Items"), ("href", .str "http://example.org/collection")]), ("items", .arr [.str "http://example.org/posts/1", .str "http://example.org/posts/2", .str "http://example.org/posts/3"])]

/-- Vocab Example 76. -/
def vocEx76 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally's blog posts"), ("type", .str "Collection"), ("totalItems", .num ⟨3, 0⟩), ("first", .str "http://example.org/collection?page=0")]

/-- Vocab Example 77. -/
def vocEx77 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally's blog posts"), ("type", .str "Collection"), ("totalItems", .num ⟨3, 0⟩), ("first", .obj [("type", .str "Link"), ("summary", .str "First Page"), ("href", .str "http://example.org/collection?page=0")])]

/-- Vocab Example 78. -/
def vocEx78 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "A simple note"), ("type", .str "Note"), ("content", .str "This is all there is."), ("generator", .obj [("type", .str "Application"), ("name", .str "Exampletron 3000")])]

/-- Vocab Example 79. -/
def vocEx79 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "A simple note"), ("type", .str "Note"), ("content", .str "This is all there is."), ("icon", .obj [("type", .str "Image"), ("name", .str "Note icon"), ("url", .str "http://example.org/note.png"), ("width", .num ⟨16, 0⟩), ("height", .num ⟨16, 0⟩)])]

/-- Vocab Example 80. -/
def vocEx80 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "A simple note"), ("type", .str "Note"), ("content", .str "A simple note"), ("icon", .arr [.obj [("type", .str "Image"), ("summary", .str "Note (16x16)"), ("url", .str "http://example.org/note1.png"), ("width", .num ⟨16, 0⟩), ("height", .num ⟨16, 0⟩)], .obj [("type", .str "Image"), ("summary", .str "Note (32x32)"), ("url", .str "http://example.org/note2.png"), ("width", .num ⟨32, 0⟩), ("height", .num ⟨32, 0⟩)]])]

/-- Vocab Example 81. -/
def vocEx81 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("name", .str "A simple note"), ("type", .str "Note"), ("content", .str "This is all there is."), ("image", .obj [("type", .str "Image"), ("name", .str "A Cat"), ("url", .str "http://example.org/cat.png")])]

/-- Vocab Example 82. -/
def vocEx82 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("name", .str "A simple note"), ("type", .str "Note"), ("content", .str "This is all there is."), ("image", .arr [.obj [("type", .str "Image"), ("name", .str "Cat 1"), ("url", .str "http://example.org/cat1.png")], .obj [("type", .str "Image"), ("name", .str "Cat 2"), ("url", .str "http://example.org/cat2.png")]])]

/-- Vocab Example 83. -/
def vocEx83 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "A simple note"), ("type", .str "Note"), ("content", .str "This is all there is."), ("inReplyTo", .obj [("summary", .str "Previous note"), ("type", .str "Note"), ("content", .str "What else is there?")])]

/-- Vocab Example 84. -/
def vocEx84 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "A simple note"), ("type", .str "Note"), ("content", .str "This is all there is."), ("inReplyTo", .str "http://example.org/posts/1")]

/-- Vocab Example 85. -/
def vocEx85 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally listened to a piece of music on the Acme Music Service"), ("type", .str "Listen"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .str "http://example.org/foo.mp3"), ("instrument", .obj [("type", .str "Service"), ("name", .str "Acme Music Service")])]

/-- Vocab Example 86. -/
def vocEx86 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "A collection"), ("type", .str "Collection"), ("totalItems", .num ⟨3, 0⟩), ("last", .str "http://example.org/collection?page=1")]

/-- Vocab Example 87. -/
def vocEx87 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "A collection"), ("type", .str "Collection"), ("totalItems", .num ⟨5, 0⟩), ("last", .obj [("type", .str "Link"), ("summary", .str "Last Page"), ("href", .str "http://example.org/collection?page=1")])]

/-- Vocab Example 88. -/
def vocEx88 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Person"), ("name", .str "Sally"), ("location", .obj [("name", .str "Over the Arabian Sea, east of Socotra Island Nature Sanctuary"), ("type", .str "Place"), ("longitude", .num ⟨1234, 2⟩), ("latitude", .num ⟨5678, 2⟩), ("altitude", .num ⟨90, 0⟩), ("units", .str "m")])]

/-- Vocab Example 89. -/
def vocEx89 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally's notes"), ("type", .str "Collection"), ("totalItems", .num ⟨2, 0⟩), ("items", .arr [.obj [("type", .str "Note"), ("name", .str "Reminder for Going-Away Party")], .obj [("type", .str "Note"), ("name", .str "Meeting 2016-11-17")]])]

/-- Vocab Example 90. -/
def vocEx90 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally's notes"), ("type", .str "OrderedCollection"), ("totalItems", .num ⟨2, 0⟩), ("orderedItems", .arr [.obj [("type", .str "Note"), ("name", .str "Meeting 2016-11-17")], .obj [("type", .str "Note"), ("name", .str "Reminder for Going-Away Party")]])]

/-- Vocab Example 91. -/
def vocEx91 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Question"), ("name", .str "What is the answer?"), ("oneOf", .arr [.obj [("type", .str "Note"), ("name", .str "Option A")], .obj [("type", .str "Note"), ("name", .str "Option B")]])]

/-- Vocab Example 92. -/
def vocEx92 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Question"), ("name", .str "What is the answer?"), ("anyOf", .arr [.obj [("type", .str "Note"), ("name", .str "Option A")], .obj [("type", .str "Note"), ("name", .str "Option B")]])]

/-- Vocab Example 93. -/
def vocEx93 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Question"), ("name", .str "What is the answer?"), ("closed", .str "2016-05-10T00:00:00Z")]

/-- Vocab Example 94. -/
def vocEx94 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally moved a post from List A to List B"), ("type", .str "Move"), ("actor", .str "http://sally.example.org"), ("object", .str "http://example.org/posts/1"), ("target", .obj [("type", .str "Collection"), ("name", .str "List B")]), ("origin", .obj [("type", .str "Collection"), ("name", .str "List A")])]

/-- Vocab Example 95. -/
def vocEx95 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Page 2 of Sally's blog posts"), ("type", .str "CollectionPage"), ("next", .str "http://example.org/collection?page=2"), ("items", .arr [.str "http://example.org/posts/1", .str "http://example.org/posts/2", .str "http://example.org/posts/3"])]

/-- Vocab Example 96. -/
def vocEx96 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Page 2 of Sally's blog posts"), ("type", .str "CollectionPage"), ("next", .obj [("type", .str "Link"), ("name", .str "Next Page"), ("href", .str "http://example.org/collection?page=2")]), ("items", .arr [.str "http://example.org/posts/1", .str "http://example.org/posts/2", .str "http://example.org/posts/3"])]

/-- Vocab Example 97. -/
def vocEx97 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally liked a post"), ("type", .str "Like"), ("actor", .str "http://sally.example.org"), ("object", .str "http://example.org/posts/1")]

/-- Vocab Example 98. -/
def vocEx98 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Like"), ("actor", .str "http://sally.example.org"), ("object", .obj [("type", .str "Note"), ("content", .str "A simple note")])]

/-- Vocab Example 99. -/
def vocEx99 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally liked a note"), ("type", .str "Like"), ("actor", .str "http://sally.example.org"), ("object", .arr [.str "http://example.org/posts/1", .obj [("type", .str "Note"), ("summary", .str "A simple note"), ("content", .str "That is a tree.")]])]

/-- Vocab Example 100. -/
def vocEx100 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Page 1 of Sally's blog posts"), ("type", .str "CollectionPage"), ("prev", .str "http://example.org/collection?page=1"), ("items", .arr [.str "http://example.org/posts/1", .str "http://example.org/posts/2", .str "http://example.org/posts/3"])]

/-- Vocab Example 101. -/
def vocEx101 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Page 1 of Sally's blog posts"), ("type", .str "CollectionPage"), ("prev", .obj [("type", .str "Link"), ("name", .str "Previous Page"), ("href", .str "http://example.org/collection?page=1")]), ("items", .arr [.str "http://example.org/posts/1", .str "http://example.org/posts/2", .str "http://example.org/posts/3"])]

/-- Vocab Example 102. -/
def vocEx102 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Video"), ("name", .str "Cool New Movie"), ("duration", .str "PT2H30M"), ("preview", .obj [("type", .str "Video"), ("name", .str "Trailer"), ("duration", .str "PT1M"), ("url", .obj [("href", .str "http://example.org/trailer.mkv"), ("mediaType", .str "video/mkv")])])]

/-- Vocab Example 103. -/
def vocEx103 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally checked that her flight was on time"), ("type", .arr [.str "Activity", .str "http://www.verbs.example/Check"]), ("actor", .str "http://sally.example.org"), ("object", .str "http://example.org/flights/1"), ("result", .obj [("type", .str "http://www.types.example/flightstatus"), ("name", .str "On Time")])]

/-- Vocab Example 104. -/
def vocEx104 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "A simple note"), ("type", .str "Note"), ("id", .str "http://www.test.example/notes/1"), ("content", .str "I am fine."), ("replies", .obj [("type", .str "Collection"), ("totalItems", .num ⟨1, 0⟩), ("items", .arr [.obj [("summary", .str "A response to the note"), ("type", .str "Note"), ("content", .str "I am glad to hear it."), ("inReplyTo", .str "http://www.test.example/notes/1")]])])]

/-- Vocab Example 105. -/
def vocEx105 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Image"), ("summary", .str "Picture of Sally"), ("url", .str "http://example.org/sally.jpg"), ("tag", .arr [.obj [("type", .str "Person"), ("id", .str "http://sally.example.org"), ("name", .str "Sally")]])]

/-- Vocab Example 106. -/
def vocEx106 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally offered the post to John"), ("type", .str "Offer"), ("actor", .str "http://sally.example.org"), ("object", .str "http://example.org/posts/1"), ("target", .str "http://john.example.org")]

/-- Vocab Example 107. -/
def vocEx107 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally offered the post to John"), ("type", .str "Offer"), ("actor", .str "http://sally.example.org"), ("object", .str "http://example.org/posts/1"), ("target", .obj [("type", .str "Person"), ("name", .str "John")])]

/-- Vocab Example 108. -/
def vocEx108 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally offered the post to John"), ("type", .str "Offer"), ("actor", .str "http://sally.example.org"), ("object", .str "http://example.org/posts/1"), ("target", .str "http://john.example.org"), ("to", .arr [.str "http://joe.example.org"])]

/-- Vocab Example 109. -/
def vocEx109 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Document"), ("name", .str "4Q Sales Forecast"), ("url", .str "http://example.org/4q-sales-forecast.pdf")]

/-- Vocab Example 110. -/
def vocEx110 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Document"), ("name", .str "4Q Sales Forecast"), ("url", .obj [("type", .str "Link"), ("href", .str "http://example.org/4q-sales-forecast.pdf")])]

/-- Vocab Example 111. -/
def vocEx111 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Document"), ("name", .str "4Q Sales Forecast"), ("url", .arr [.obj [("type", .str "Link"), ("href", .str "http://example.org/4q-sales-forecast.pdf"), ("mediaType", .str "application/pdf")], .obj [("type", .str "Link"), ("href", .str "http://example.org/4q-sales-forecast.html"), ("mediaType", .str "text/html")]])]

/-- Vocab Example 112. -/
def vocEx112 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("name", .str "Liu Gu Lu Cun, Pingdu, Qingdao, Shandong, China"), ("type", .str "Place"), ("latitude", .num ⟨3675, 2⟩), ("longitude", .num ⟨1197667, 4⟩), ("accuracy", .num ⟨945, 1⟩)]

/-- Vocab Example 113. -/
def vocEx113 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Place"), ("name", .str "Fresno Area"), ("altitude", .num ⟨150, 1⟩), ("latitude", .num ⟨3675, 2⟩), ("longitude", .num ⟨1197667, 4⟩), ("units", .str "miles")]

/-- Vocab Example 114. -/
def vocEx114 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "A simple note"), ("type", .str "Note"), ("content", .str "A <em>simple</em> note")]

/-- Vocab Example 115. -/
def vocEx115 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "A simple note"), ("type", .str "Note"), ("contentMap", .obj [("en", .str "A <em>simple</em> note"), ("es", .str "Una nota <em>sencilla</em>"), ("zh-Hans", .str "一段<em>简单的</em>笔记")])]

/-- Vocab Example 116. -/
def vocEx116 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "A simple note"), ("type", .str "Note"), ("mediaType", .str "text/markdown"), ("content", .str "## A simple note\nA simple markdown `note`")]

/-- Vocab Example 117. -/
def vocEx117 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Note"), ("name", .str "A simple note")]

/-- Vocab Example 118. -/
def vocEx118 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Note"), ("nameMap", .obj [("en", .str "A simple note"), ("es", .str "Una nota sencilla"), ("zh-Hans", .str "一段简单的笔记")])]

/-- Vocab Example 119. -/
def vocEx119 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Video"), ("name", .str "Birds Flying"), ("url", .str "http://example.org/video.mkv"), ("duration", .str "PT2H")]

/-- Vocab Example 120. -/
def vocEx120 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Link"), ("href", .str "http://example.org/image.png"), ("height", .num ⟨100, 0⟩), ("width", .num ⟨100, 0⟩)]


end Owl2Verify.SemWeb.Full.ActivityStreams
