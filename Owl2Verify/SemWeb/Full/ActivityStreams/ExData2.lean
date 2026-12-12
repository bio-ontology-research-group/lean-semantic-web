import Owl2Verify.SemWeb.Full.ActivityStreams.Model
/-!
# Vocabulary examples 1 to 60

Converted mechanically from the saved HTML of the Recommendations (the `<pre>` block of each
numbered example, parsed as JSON with key order and number literals kept) and from the code blocks
of the errata page. Numbers are decimals `⟨mantissa, exponent⟩`.
-/
namespace Owl2Verify.SemWeb.Full.ActivityStreams


/-- Vocab Example 1. -/
def vocEx1 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Object"), ("id", .str "http://www.test.example/object/1"), ("name", .str "A Simple, non-specific object")]

/-- Vocab Example 2. -/
def vocEx2 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Link"), ("href", .str "http://example.org/abc"), ("hreflang", .str "en"), ("mediaType", .str "text/html"), ("name", .str "An example link")]

/-- Vocab Example 3. -/
def vocEx3 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Activity"), ("summary", .str "Sally did something to a note"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .obj [("type", .str "Note"), ("name", .str "A Note")])]

/-- Vocab Example 4. -/
def vocEx4 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Travel"), ("summary", .str "Sally went to work"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("target", .obj [("type", .str "Place"), ("name", .str "Work")])]

/-- Vocab Example 5. -/
def vocEx5 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally's notes"), ("type", .str "Collection"), ("totalItems", .num ⟨2, 0⟩), ("items", .arr [.obj [("type", .str "Note"), ("name", .str "A Simple Note")], .obj [("type", .str "Note"), ("name", .str "Another Simple Note")]])]

/-- Vocab Example 6. -/
def vocEx6 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally's notes"), ("type", .str "OrderedCollection"), ("totalItems", .num ⟨2, 0⟩), ("orderedItems", .arr [.obj [("type", .str "Note"), ("name", .str "A Simple Note")], .obj [("type", .str "Note"), ("name", .str "Another Simple Note")]])]

/-- Vocab Example 7. -/
def vocEx7 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Page 1 of Sally's notes"), ("type", .str "CollectionPage"), ("id", .str "http://example.org/foo?page=1"), ("partOf", .str "http://example.org/foo"), ("items", .arr [.obj [("type", .str "Note"), ("name", .str "A Simple Note")], .obj [("type", .str "Note"), ("name", .str "Another Simple Note")]])]

/-- Vocab Example 8. -/
def vocEx8 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Page 1 of Sally's notes"), ("type", .str "OrderedCollectionPage"), ("id", .str "http://example.org/foo?page=1"), ("partOf", .str "http://example.org/foo"), ("orderedItems", .arr [.obj [("type", .str "Note"), ("name", .str "A Simple Note")], .obj [("type", .str "Note"), ("name", .str "Another Simple Note")]])]

/-- Vocab Example 9. -/
def vocEx9 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally accepted an invitation to a party"), ("type", .str "Accept"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .obj [("type", .str "Invite"), ("actor", .str "http://john.example.org"), ("object", .obj [("type", .str "Event"), ("name", .str "Going-Away Party for Jim")])])]

/-- Vocab Example 10. -/
def vocEx10 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally accepted Joe into the club"), ("type", .str "Accept"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .obj [("type", .str "Person"), ("name", .str "Joe")]), ("target", .obj [("type", .str "Group"), ("name", .str "The Club")])]

/-- Vocab Example 11. -/
def vocEx11 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally tentatively accepted an invitation to a party"), ("type", .str "TentativeAccept"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .obj [("type", .str "Invite"), ("actor", .str "http://john.example.org"), ("object", .obj [("type", .str "Event"), ("name", .str "Going-Away Party for Jim")])])]

/-- Vocab Example 12. -/
def vocEx12 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally added an object"), ("type", .str "Add"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .str "http://example.org/abc")]

/-- Vocab Example 13. -/
def vocEx13 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally added a picture of her cat to her cat picture collection"), ("type", .str "Add"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .obj [("type", .str "Image"), ("name", .str "A picture of my cat"), ("url", .str "http://example.org/img/cat.png")]), ("origin", .obj [("type", .str "Collection"), ("name", .str "Camera Roll")]), ("target", .obj [("type", .str "Collection"), ("name", .str "My Cat Pictures")])]

/-- Vocab Example 14. -/
def vocEx14 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally arrived at work"), ("type", .str "Arrive"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("location", .obj [("type", .str "Place"), ("name", .str "Work")]), ("origin", .obj [("type", .str "Place"), ("name", .str "Home")])]

/-- Vocab Example 15. -/
def vocEx15 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally created a note"), ("type", .str "Create"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .obj [("type", .str "Note"), ("name", .str "A Simple Note"), ("content", .str "This is a simple note")])]

/-- Vocab Example 16. -/
def vocEx16 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally deleted a note"), ("type", .str "Delete"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .str "http://example.org/notes/1"), ("origin", .obj [("type", .str "Collection"), ("name", .str "Sally's Notes")])]

/-- Vocab Example 17. -/
def vocEx17 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally followed John"), ("type", .str "Follow"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .obj [("type", .str "Person"), ("name", .str "John")])]

/-- Vocab Example 18. -/
def vocEx18 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally ignored a note"), ("type", .str "Ignore"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .str "http://example.org/notes/1")]

/-- Vocab Example 19. -/
def vocEx19 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally joined a group"), ("type", .str "Join"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .obj [("type", .str "Group"), ("name", .str "A Simple Group")])]

/-- Vocab Example 20. -/
def vocEx20 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally left work"), ("type", .str "Leave"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .obj [("type", .str "Place"), ("name", .str "Work")])]

/-- Vocab Example 21. -/
def vocEx21 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally left a group"), ("type", .str "Leave"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .obj [("type", .str "Group"), ("name", .str "A Simple Group")])]

/-- Vocab Example 22. -/
def vocEx22 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally liked a note"), ("type", .str "Like"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .str "http://example.org/notes/1")]

/-- Vocab Example 23. -/
def vocEx23 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally offered 50% off to Lewis"), ("type", .str "Offer"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .obj [("type", .str "http://www.types.example/ProductOffer"), ("name", .str "50% Off!")]), ("target", .obj [("type", .str "Person"), ("name", .str "Lewis")])]

/-- Vocab Example 24. -/
def vocEx24 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally invited John and Lisa to a party"), ("type", .str "Invite"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .obj [("type", .str "Event"), ("name", .str "A Party")]), ("target", .arr [.obj [("type", .str "Person"), ("name", .str "John")], .obj [("type", .str "Person"), ("name", .str "Lisa")]])]

/-- Vocab Example 25. -/
def vocEx25 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally rejected an invitation to a party"), ("type", .str "Reject"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .obj [("type", .str "Invite"), ("actor", .str "http://john.example.org"), ("object", .obj [("type", .str "Event"), ("name", .str "Going-Away Party for Jim")])])]

/-- Vocab Example 26. -/
def vocEx26 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally tentatively rejected an invitation to a party"), ("type", .str "TentativeReject"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .obj [("type", .str "Invite"), ("actor", .str "http://john.example.org"), ("object", .obj [("type", .str "Event"), ("name", .str "Going-Away Party for Jim")])])]

/-- Vocab Example 27. -/
def vocEx27 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally removed a note from her notes folder"), ("type", .str "Remove"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .str "http://example.org/notes/1"), ("target", .obj [("type", .str "Collection"), ("name", .str "Notes Folder")])]

/-- Vocab Example 28. -/
def vocEx28 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "The moderator removed Sally from a group"), ("type", .str "Remove"), ("actor", .obj [("type", .str "http://example.org/Role"), ("name", .str "The Moderator")]), ("object", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("origin", .obj [("type", .str "Group"), ("name", .str "A Simple Group")])]

/-- Vocab Example 29. -/
def vocEx29 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally retracted her offer to John"), ("type", .str "Undo"), ("actor", .str "http://sally.example.org"), ("object", .obj [("type", .str "Offer"), ("actor", .str "http://sally.example.org"), ("object", .str "http://example.org/posts/1"), ("target", .str "http://john.example.org")])]

/-- Vocab Example 30. -/
def vocEx30 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally updated her note"), ("type", .str "Update"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .str "http://example.org/notes/1")]

/-- Vocab Example 31. -/
def vocEx31 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally read an article"), ("type", .str "View"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .obj [("type", .str "Article"), ("name", .str "What You Should Know About Activity Streams")])]

/-- Vocab Example 32. -/
def vocEx32 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally listened to a piece of music"), ("type", .str "Listen"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .str "http://example.org/music.mp3")]

/-- Vocab Example 33. -/
def vocEx33 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally read a blog post"), ("type", .str "Read"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .str "http://example.org/posts/1")]

/-- Vocab Example 34. -/
def vocEx34 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally moved a post from List A to List B"), ("type", .str "Move"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("object", .str "http://example.org/posts/1"), ("target", .obj [("type", .str "Collection"), ("name", .str "List B")]), ("origin", .obj [("type", .str "Collection"), ("name", .str "List A")])]

/-- Vocab Example 35. -/
def vocEx35 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally went home from work"), ("type", .str "Travel"), ("actor", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("target", .obj [("type", .str "Place"), ("name", .str "Home")]), ("origin", .obj [("type", .str "Place"), ("name", .str "Work")])]

/-- Vocab Example 36. -/
def vocEx36 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally announced that she had arrived at work"), ("type", .str "Announce"), ("actor", .obj [("type", .str "Person"), ("id", .str "http://sally.example.org"), ("name", .str "Sally")]), ("object", .obj [("type", .str "Arrive"), ("actor", .str "http://sally.example.org"), ("location", .obj [("type", .str "Place"), ("name", .str "Work")])])]

/-- Vocab Example 37. -/
def vocEx37 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally blocked Joe"), ("type", .str "Block"), ("actor", .str "http://sally.example.org"), ("object", .str "http://joe.example.org")]

/-- Vocab Example 38. -/
def vocEx38 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally flagged an inappropriate note"), ("type", .str "Flag"), ("actor", .str "http://sally.example.org"), ("object", .obj [("type", .str "Note"), ("content", .str "An inappropriate note")])]

/-- Vocab Example 39. -/
def vocEx39 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally disliked a post"), ("type", .str "Dislike"), ("actor", .str "http://sally.example.org"), ("object", .str "http://example.org/posts/1")]

/-- Vocab Example 40. -/
def vocEx40 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Question"), ("name", .str "What is the answer?"), ("oneOf", .arr [.obj [("type", .str "Note"), ("name", .str "Option A")], .obj [("type", .str "Note"), ("name", .str "Option B")]])]

/-- Vocab Example 41. -/
def vocEx41 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Question"), ("name", .str "What is the answer?"), ("closed", .str "2016-05-10T00:00:00Z")]

/-- Vocab Example 42. -/
def vocEx42 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Application"), ("name", .str "Exampletron 3000")]

/-- Vocab Example 43. -/
def vocEx43 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Group"), ("name", .str "Big Beards of Austin")]

/-- Vocab Example 44. -/
def vocEx44 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Organization"), ("name", .str "Example Co.")]

/-- Vocab Example 45. -/
def vocEx45 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Person"), ("name", .str "Sally Smith")]

/-- Vocab Example 46. -/
def vocEx46 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Service"), ("name", .str "Acme Web Service")]

/-- Vocab Example 47. -/
def vocEx47 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Sally is an acquaintance of John"), ("type", .str "Relationship"), ("subject", .obj [("type", .str "Person"), ("name", .str "Sally")]), ("relationship", .str "http://purl.org/vocab/relationship/acquaintanceOf"), ("object", .obj [("type", .str "Person"), ("name", .str "John")])]

/-- Vocab Example 48. -/
def vocEx48 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Article"), ("name", .str "What a Crazy Day I Had"), ("content", .str "<div>... you will never believe ...</div>"), ("attributedTo", .str "http://sally.example.org")]

/-- Vocab Example 49. -/
def vocEx49 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Document"), ("name", .str "4Q Sales Forecast"), ("url", .str "http://example.org/4q-sales-forecast.pdf")]

/-- Vocab Example 50. -/
def vocEx50 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Audio"), ("name", .str "Interview With A Famous Technologist"), ("url", .obj [("type", .str "Link"), ("href", .str "http://example.org/podcast.mp3"), ("mediaType", .str "audio/mp3")])]

/-- Vocab Example 51. -/
def vocEx51 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Image"), ("name", .str "Cat Jumping on Wagon"), ("url", .arr [.obj [("type", .str "Link"), ("href", .str "http://example.org/image.jpeg"), ("mediaType", .str "image/jpeg")], .obj [("type", .str "Link"), ("href", .str "http://example.org/image.png"), ("mediaType", .str "image/png")]])]

/-- Vocab Example 52. -/
def vocEx52 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Video"), ("name", .str "Puppy Plays With Ball"), ("url", .str "http://example.org/video.mkv"), ("duration", .str "PT2H")]

/-- Vocab Example 53. -/
def vocEx53 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Note"), ("name", .str "A Word of Warning"), ("content", .str "Looks like it is going to rain today. Bring an umbrella!")]

/-- Vocab Example 54. -/
def vocEx54 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Page"), ("name", .str "Omaha Weather Report"), ("url", .str "http://example.org/weather-in-omaha.html")]

/-- Vocab Example 55. -/
def vocEx55 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Event"), ("name", .str "Going-Away Party for Jim"), ("startTime", .str "2014-12-31T23:00:00-08:00"), ("endTime", .str "2015-01-01T06:00:00-08:00")]

/-- Vocab Example 56. -/
def vocEx56 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Place"), ("name", .str "Work")]

/-- Vocab Example 57. -/
def vocEx57 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Place"), ("name", .str "Fresno Area"), ("latitude", .num ⟨3675, 2⟩), ("longitude", .num ⟨1197667, 4⟩), ("radius", .num ⟨15, 0⟩), ("units", .str "miles")]

/-- Vocab Example 58. -/
def vocEx58 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("summary", .str "Mention of Joe by Carrie in her note"), ("type", .str "Mention"), ("href", .str "http://example.org/joe"), ("name", .str "Joe")]

/-- Vocab Example 59. -/
def vocEx59 : Json :=
  .obj [("@context", .str "https://www.w3.org/ns/activitystreams"), ("type", .str "Profile"), ("summary", .str "Sally's Profile"), ("describes", .obj [("type", .str "Person"), ("name", .str "Sally Smith")])]

/-- Vocab Example 60. -/
def vocEx60 : Json :=
  .obj [("type", .str "OrderedCollection"), ("totalItems", .num ⟨3, 0⟩), ("name", .str "Vacation photos 2016"), ("orderedItems", .arr [.obj [("type", .str "Image"), ("id", .str "http://image.example/1")], .obj [("type", .str "Tombstone"), ("formerType", .str "Image"), ("id", .str "http://image.example/2"), ("deleted", .str "2016-03-17T00:00:00Z")], .obj [("type", .str "Image"), ("id", .str "http://image.example/3")]])]


end Owl2Verify.SemWeb.Full.ActivityStreams
