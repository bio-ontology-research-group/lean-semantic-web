import Owl2Verify.SemWeb.Full.ActivityStreams.Model
/-!
# Vocabulary examples 121 to 159 and the errata versions

Converted mechanically from the saved HTML of the Recommendations (the `<pre>` block of each
numbered example, parsed as JSON with key order and number literals kept) and from the code blocks
of the errata page. Numbers are decimals `⟨mantissa, exponent⟩`.
-/
namespace Owl2Verify.SemWeb.Full.ActivityStreams


/-- Vocab Example 121. -/
def vocEx121 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Link"), ("href", .str "http://example.org/abc"), ("mediaType", .str "text/html"), ("name", .str "Previous")]

/-- Vocab Example 122. -/
def vocEx122 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Link"), ("href", .str "http://example.org/abc"), ("hreflang", .str "en"), ("mediaType", .str "text/html"), ("name", .str "Previous")]

/-- Vocab Example 123. -/
def vocEx123 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Page 1 of Sally's notes"), ("type", .str "CollectionPage"), ("id", .str "http://example.org/collection?page=1"), ("partOf", .str "http://example.org/collection"), ("items", .arr [.obj [("type", .str "Note"), ("name", .str "Pizza Toppings to Try")], .obj [("type", .str "Note"), ("name", .str "Thought about California")]])]

/-- Vocab Example 124. -/
def vocEx124 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Place"), ("name", .str "Fresno Area"), ("latitude", .num ⟨3675, 2⟩), ("longitude", .num ⟨1197667, 4⟩), ("radius", .num ⟨15, 0⟩), ("units", .str "miles")]

/-- Vocab Example 125. -/
def vocEx125 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Place"), ("name", .str "Fresno Area"), ("latitude", .num ⟨3675, 2⟩), ("longitude", .num ⟨1197667, 4⟩), ("radius", .num ⟨15, 0⟩), ("units", .str "miles")]

/-- Vocab Example 126. -/
def vocEx126 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Link"), ("href", .str "http://example.org/abc"), ("hreflang", .str "en"), ("mediaType", .str "text/html"), ("name", .str "Next")]

/-- Vocab Example 127. -/
def vocEx127 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Event"), ("name", .str "Going-Away Party for Jim"), ("startTime", .str "2014-12-31T23:00:00-08:00"), ("endTime", .str "2015-01-01T06:00:00-08:00")]

/-- Vocab Example 128. -/
def vocEx128 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "A simple note"), ("type", .str "Note"), ("content", .str "Fish swim."), ("published", .str "2014-12-12T12:12:12Z")]

/-- Vocab Example 129. -/
def vocEx129 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Event"), ("name", .str "Going-Away Party for Jim"), ("startTime", .str "2014-12-31T23:00:00-08:00"), ("endTime", .str "2015-01-01T06:00:00-08:00")]

/-- Vocab Example 130. -/
def vocEx130 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Place"), ("name", .str "Fresno Area"), ("latitude", .num ⟨3675, 2⟩), ("longitude", .num ⟨1197667, 4⟩), ("radius", .num ⟨15, 0⟩), ("units", .str "miles")]

/-- Vocab Example 131. -/
def vocEx131 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Link"), ("href", .str "http://example.org/abc"), ("hreflang", .str "en"), ("mediaType", .str "text/html"), ("name", .str "Preview"), ("rel", .arr [.str "canonical", .str "preview"])]

/-- Vocab Example 132. -/
def vocEx132 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Page 1 of Sally's notes"), ("type", .str "OrderedCollectionPage"), ("startIndex", .num ⟨0, 0⟩), ("orderedItems", .arr [.obj [("type", .str "Note"), ("name", .str "Density of Water")], .obj [("type", .str "Note"), ("name", .str "Air Mattress Idea")]])]

/-- Vocab Example 133. -/
def vocEx133 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("name", .str "Cane Sugar Processing"), ("type", .str "Note"), ("summary", .str "A simple <em>note</em>")]

/-- Vocab Example 134. -/
def vocEx134 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("name", .str "Cane Sugar Processing"), ("type", .str "Note"), ("summaryMap", .obj [("en", .str "A simple <em>note</em>"), ("es", .str "Una <em>nota</em> sencilla"), ("zh-Hans", .str "一段<em>简单的</em>笔记")])]

/-- Vocab Example 135. -/
def vocEx135 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally's notes"), ("type", .str "Collection"), ("totalItems", .num ⟨2, 0⟩), ("items", .arr [.obj [("type", .str "Note"), ("name", .str "Which Staircase Should I Use")], .obj [("type", .str "Note"), ("name", .str "Something to Remember")]])]

/-- Vocab Example 136. -/
def vocEx136 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Place"), ("name", .str "Fresno Area"), ("latitude", .num ⟨3675, 2⟩), ("longitude", .num ⟨1197667, 4⟩), ("radius", .num ⟨15, 0⟩), ("units", .str "miles")]

/-- Vocab Example 137. -/
def vocEx137 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("name", .str "Cranberry Sauce Idea"), ("type", .str "Note"), ("content", .str "Mush it up so it does not have the same shape as the can."), ("updated", .str "2014-12-12T12:12:12Z")]

/-- Vocab Example 138. -/
def vocEx138 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Link"), ("href", .str "http://example.org/image.png"), ("height", .num ⟨100, 0⟩), ("width", .num ⟨100, 0⟩)]

/-- Vocab Example 139. -/
def vocEx139 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally is an acquaintance of John's"), ("type", .str "Relationship"), ("subject", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("relationship", .str "http://purl.org/vocab/relationship/acquaintanceOf"), ("object", .obj [("type", .str "Person"), ("name", .str "John")])]

/-- Vocab Example 140. -/
def vocEx140 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally is an acquaintance of John's"), ("type", .str "Relationship"), ("subject", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("relationship", .str "http://purl.org/vocab/relationship/acquaintanceOf"), ("object", .obj [("type", .str "Person"), ("name", .str "John")])]

/-- Vocab Example 141. -/
def vocEx141 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally's profile"), ("type", .str "Profile"), ("describes", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("url", .str "http://sally.example.org")]

/-- Vocab Example 142. -/
def vocEx142 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "This image has been deleted"), ("type", .str "Tombstone"), ("formerType", .str "Image"), ("url", .str "http://example.org/image/2")]

/-- Vocab Example 143. -/
def vocEx143 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "This image has been deleted"), ("type", .str "Tombstone"), ("deleted", .str "2016-05-03T00:00:00Z")]

/-- Vocab Example 144. -/
def vocEx144 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Activities in Project XYZ"), ("type", .str "Collection"), ("items", .arr [.obj [("summary", .str "Sally created a note"), ("type", .str "Create"), ("id", .str "http://activities.example.com/1"), ("actor", .str "http://sally.example.org"), ("object", .obj [("summary", .str "A note"), ("type", .str "Note"), ("id", .str "http://notes.example.com/1"), ("content", .str "A note")]), ("context", .obj [("type", .str "http://example.org/Project"), ("name", .str "Project XYZ")]), ("audience", .obj [("type", .str "Group"), ("name", .str "Project XYZ Working Group")]), ("to", .str "http://john.example.org")], .obj [("summary", .str "John liked Sally's note"), ("type", .str "Like"), ("id", .str "http://activities.example.com/1"), ("actor", .str "http://john.example.org"), ("object", .str "http://notes.example.com/1"), ("context", .obj [("type", .str "http://example.org/Project"), ("name", .str "Project XYZ")]), ("audience", .obj [("type", .str "Group"), ("name", .str "Project XYZ Working Group")]), ("to", .str "http://sally.example.org")]])]

/-- Vocab Example 145. -/
def vocEx145 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally's friends list"), ("type", .str "Collection"), ("items", .arr [.obj [("summary", .str "Sally is influenced by Joe"), ("type", .str "Relationship"), ("subject", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("relationship", .str "http://purl.org/vocab/relationship/influencedBy"), ("object", .obj [("type", .str "Person"), ("name", .str "Joe")])], .obj [("summary", .str "Sally is a friend of Jane"), ("type", .str "Relationship"), ("subject", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("relationship", .str "http://purl.org/vocab/relationship/friendOf"), ("object", .obj [("type", .str "Person"), ("name", .str "Jane")])]])]

/-- Vocab Example 146. -/
def vocEx146 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally became a friend of Matt"), ("type", .str "Create"), ("actor", .str "http://sally.example.org"), ("object", .obj [("type", .str "Relationship"), ("subject", .str "http://sally.example.org"), ("relationship", .str "http://purl.org/vocab/relationship/friendOf"), ("object", .str "http://matt.example.org"), ("startTime", .str "2015-04-21T12:34:56")])]

/-- Vocab Example 147. -/
def vocEx147 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("id", .str "http://example.org/connection-requests/123"), ("summary", .str "Sally requested to be a friend of John"), ("type", .str "Offer"), ("actor", .str "acct:sally@example.org"), ("object", .obj [("summary", .str "Sally and John's friendship"), ("id", .str "http://example.org/connections/123"), ("type", .str "Relationship"), ("subject", .str "acct:sally@example.org"), ("relationship", .str "http://purl.org/vocab/relationship/friendOf"), ("object", .str "acct:john@example.org")]), ("target", .str "acct:john@example.org")]

/-- Vocab Example 148. -/
def vocEx148 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally and John's relationship history"), ("type", .str "Collection"), ("items", .arr [.obj [("summary", .str "John accepted Sally's friend request"), ("id", .str "http://example.org/activities/122"), ("type", .str "Accept"), ("actor", .str "acct:john@example.org"), ("object", .str "http://example.org/connection-requests/123"), ("inReplyTo", .str "http://example.org/connection-requests/123"), ("context", .str "http://example.org/connections/123"), ("result", .arr [.str "http://example.org/activities/123", .str "http://example.org/activities/124", .str "http://example.org/activities/125", .str "http://example.org/activities/126"])], .obj [("summary", .str "John followed Sally"), ("id", .str "http://example.org/activities/123"), ("type", .str "Follow"), ("actor", .str "acct:john@example.org"), ("object", .str "acct:sally@example.org"), ("context", .str "http://example.org/connections/123")], .obj [("summary", .str "Sally followed John"), ("id", .str "http://example.org/activities/124"), ("type", .str "Follow"), ("actor", .str "acct:sally@example.org"), ("object", .str "acct:john@example.org"), ("context", .str "http://example.org/connections/123")], .obj [("summary", .str "John added Sally to his friends list"), ("id", .str "http://example.org/activities/125"), ("type", .str "Add"), ("actor", .str "acct:john@example.org"), ("object", .str "http://example.org/connections/123"), ("target", .obj [("type", .str "Collection"), ("summary", .str "John's Connections")]), ("context", .str "http://example.org/connections/123")], .obj [("summary", .str "Sally added John to her friends list"), ("id", .str "http://example.org/activities/126"), ("type", .str "Add"), ("actor", .str "acct:sally@example.org"), ("object", .str "http://example.org/connections/123"), ("target", .obj [("type", .str "Collection"), ("summary", .str "Sally's Connections")]), ("context", .str "http://example.org/connections/123")]])]

/-- Vocab Example 149. -/
def vocEx149 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Place"), ("name", .str "San Francisco, CA")]

/-- Vocab Example 150. -/
def vocEx150 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Place"), ("name", .str "San Francisco, CA"), ("longitude", .str "122.4167"), ("latitude", .str "37.7833")]

/-- Vocab Example 151. -/
def vocEx151 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("name", .str "A question about robots"), ("id", .str "http://help.example.org/question/1"), ("type", .str "Question"), ("content", .str "I'd like to build a robot to feed my cat. Should I use Arduino or Raspberry Pi?")]

/-- Vocab Example 152. -/
def vocEx152 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("id", .str "http://polls.example.org/question/1"), ("name", .str "A question about robots"), ("type", .str "Question"), ("content", .str "I'd like to build a robot to feed my cat. Which platform is best?"), ("oneOf", .arr [.obj [("name", .str "arduino")], .obj [("name", .str "raspberry pi")]])]

/-- Vocab Example 153. -/
def vocEx153 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("attributedTo", .str "http://sally.example.org"), ("inReplyTo", .str "http://polls.example.org/question/1"), ("name", .str "arduino")]

/-- Vocab Example 154. -/
def vocEx154 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("name", .str "A question about robots"), ("id", .str "http://polls.example.org/question/1"), ("type", .str "Question"), ("content", .str "I'd like to build a robot to feed my cat. Which platform is best?"), ("oneOf", .arr [.obj [("name", .str "arduino")], .obj [("name", .str "raspberry pi")]]), ("replies", .obj [("type", .str "Collection"), ("totalItems", .num ⟨3, 0⟩), ("items", .arr [.obj [("attributedTo", .str "http://sally.example.org"), ("inReplyTo", .str "http://polls.example.org/question/1"), ("name", .str "arduino")], .obj [("attributedTo", .str "http://joe.example.org"), ("inReplyTo", .str "http://polls.example.org/question/1"), ("name", .str "arduino")], .obj [("attributedTo", .str "http://john.example.org"), ("inReplyTo", .str "http://polls.example.org/question/1"), ("name", .str "raspberry pi")]])]), ("result", .obj [("type", .str "Note"), ("content", .str "Users are favoriting &quot;arduino&quot; by a 33% margin.")])]

/-- Vocab Example 155. -/
def vocEx155 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "History of John's note"), ("type", .str "Collection"), ("items", .arr [.obj [("summary", .str "Sally liked John's note"), ("type", .str "Like"), ("actor", .str "http://sally.example.org"), ("id", .str "http://activities.example.com/1"), ("published", .str "2015-11-12T12:34:56Z"), ("object", .obj [("summary", .str "John's note"), ("type", .str "Note"), ("id", .str "http://notes.example.com/1"), ("attributedTo", .str "http://john.example.org"), ("content", .str "My note")])], .obj [("summary", .str "Sally disliked John's note"), ("type", .str "Dislike"), ("actor", .str "http://sally.example.org"), ("id", .str "http://activities.example.com/2"), ("published", .str "2015-12-11T21:43:56Z"), ("object", .obj [("summary", .str "John's note"), ("type", .str "Note"), ("id", .str "http://notes.example.com/1"), ("attributedTo", .str "http://john.example.org"), ("content", .str "My note")])]])]

/-- Vocab Example 156. -/
def vocEx156 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "History of John's note"), ("type", .str "Collection"), ("items", .arr [.obj [("summary", .str "Sally liked John's note"), ("type", .str "Like"), ("id", .str "http://activities.example.com/1"), ("actor", .str "http://sally.example.org"), ("published", .str "2015-11-12T12:34:56Z"), ("object", .obj [("summary", .str "John's note"), ("type", .str "Note"), ("id", .str "http://notes.example.com/1"), ("attributedTo", .str "http://john.example.org"), ("content", .str "My note")])], .obj [("summary", .str "Sally no longer likes John's note"), ("type", .str "Undo"), ("id", .str "http://activities.example.com/2"), ("actor", .str "http://sally.example.org"), ("published", .str "2015-12-11T21:43:56Z"), ("object", .str "http://activities.example.com/1")]])]

-- Vocab Example 157 is not valid JSON as published (Invalid control character at: line 5 column 70 (char 174)); see `vocEx157e` (errata).

/-- Vocab Example 158. -/
def vocEx158 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("name", .str "A thank-you note"), ("type", .str "Note"), ("content", .str "Thank you @sally for all your hard work! #givingthanks"), ("tag", .arr [.obj [("type", .str "Mention"), ("href", .str "http://example.org/people/sally"), ("name", .str "@sally")], .obj [("id", .str "http://example.org/tags/givingthanks"), ("name", .str "#givingthanks")]])]

/-- Vocab Example 159. -/
def vocEx159 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally moved the sales figures from Folder A to Folder B"), ("type", .str "Move"), ("actor", .str "http://sally.example.org"), ("object", .obj [("type", .str "Document"), ("name", .str "sales figures")]), ("origin", .obj [("type", .str "Collection"), ("name", .str "Folder A")]), ("target", .obj [("type", .str "Collection"), ("name", .str "Folder B")])]

/-- Errata version of Vocab Example 150. -/
def vocEx150e : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Place"), ("name", .str "San Francisco, CA"), ("longitude", .num ⟨1224167, 4⟩), ("latitude", .num ⟨377833, 4⟩)]

/-- Errata version of Vocab Example 80. -/
def vocEx80e : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "A simple note"), ("type", .str "Note"), ("content", .str "A simple note"), ("icon", .arr [.obj [("type", .str "Image"), ("summary", .str "Note (16x16)"), ("url", .obj [("type", .str "Link"), ("href", .str "http://example.org/note1.png"), ("width", .num ⟨16, 0⟩), ("height", .num ⟨16, 0⟩)])], .obj [("type", .str "Image"), ("summary", .str "Note (32x32)"), ("url", .obj [("type", .str "Link"), ("href", .str "http://example.org/note2.png"), ("width", .num ⟨32, 0⟩), ("height", .num ⟨32, 0⟩)])]])]

/-- Errata version of Vocab Example 58. -/
def vocEx58e : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Mention"), ("href", .str "http://example.org/joe"), ("name", .str "Joe")]

/-- Errata version of Vocab Example 60. -/
def vocEx60e : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "OrderedCollection"), ("totalItems", .num ⟨3, 0⟩), ("name", .str "Vacation photos 2016"), ("orderedItems", .arr [.obj [("type", .str "Image"), ("id", .str "http://image.example/1")], .obj [("type", .str "Tombstone"), ("formerType", .str "Image"), ("id", .str "http://image.example/2"), ("deleted", .str "2016-03-17T00:00:00Z")], .obj [("type", .str "Image"), ("id", .str "http://image.example/3")]])]

/-- Errata version of Vocab Example 79. -/
def vocEx79e : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "A simple note"), ("type", .str "Note"), ("content", .str "This is all there is."), ("icon", .obj [("type", .str "Image"), ("name", .str "Note icon"), ("url", .obj [("href", .str "http://example.org/note.png"), ("type", .str "Link"), ("width", .num ⟨16, 0⟩), ("height", .num ⟨16, 0⟩)])])]

/-- Errata version of Vocab Example 157. -/
def vocEx157e : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("name", .str "A thank-you note"), ("type", .str "Note"), ("content", .str "Thank you <a href='http://sally.example.org'>@sally</a> for all your hard work! <a href='http://example.org/tags/givingthanks'>#givingthanks</a>"), ("to", .obj [("name", .str "Sally"), ("type", .str "Person"), ("id", .str "http://sally.example.org")]), ("tag", .obj [("id", .str "http://example.org/tags/givingthanks"), ("name", .str "#givingthanks")])]

/-- Errata version of Vocab Example 102. -/
def vocEx102e : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Video"), ("name", .str "Cool New Movie"), ("duration", .str "PT2H30M"), ("preview", .obj [("type", .str "Video"), ("name", .str "Trailer"), ("duration", .str "PT1M"), ("url", .obj [("type", .str "Link"), ("href", .str "http://example.org/trailer.mkv"), ("mediaType", .str "video/mkv")])])]

/-- Errata version of Vocab Example 75. -/
def vocEx75e : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally's blog posts"), ("type", .str "Collection"), ("totalItems", .num ⟨3, 0⟩), ("current", .obj [("type", .str "Link"), ("name", .str "Most Recent Items"), ("href", .str "http://example.org/collection")]), ("items", .arr [.str "http://example.org/posts/1", .str "http://example.org/posts/2", .str "http://example.org/posts/3"])]

/-- Errata version of Vocab Example 77. -/
def vocEx77e : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally's blog posts"), ("type", .str "Collection"), ("totalItems", .num ⟨3, 0⟩), ("first", .obj [("type", .str "Link"), ("name", .str "First Page"), ("href", .str "http://example.org/collection?page=0")])]

/-- Errata version of Vocab Example 87. -/
def vocEx87e : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "A collection"), ("type", .str "Collection"), ("totalItems", .num ⟨5, 0⟩), ("last", .obj [("type", .str "Link"), ("name", .str "Last Page"), ("href", .str "http://example.org/collection?page=1")])]


end Owl2Verify.SemWeb.Full.ActivityStreams
