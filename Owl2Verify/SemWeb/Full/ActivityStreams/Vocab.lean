import Owl2Verify.SemWeb.Full.ActivityStreams.Grammar
/-!
# Activity Vocabulary: types and properties as data

Vocab Sections 2 (Core Types), 3 (Extended Types: 3.1 Activity Types, 3.2 Actor Types, 3.3 Object
and Link Types) and 4 (Properties). Every row of every term table is transcribed: for types the
URI, "Extends", "Disjoint With" and "Properties" rows; for properties the URI, "Domain", "Range",
"Subproperty Of" and "Functional" rows. The tables below were produced mechanically from the
saved HTML of the Recommendation (one `<tbody>` per term) and then checked by hand.

Vocab Section 4: "The "Domain" indicates the type of Object the property term applies to. The
"Range" indicates the type of value the property term can have. Certain properties are marked
as a "Subproperty Of" another term, meaning that the term is a specialization of the referenced
term. ... Properties marked as being "Functional" can have only one value. Items not marked as
"Functional" can have multiple values."

The "Notes" rows are prose; their normative sentences (Question, name, duration, hreflang, rel)
are translated in the checks of `Model`.
-/
namespace Owl2Verify.SemWeb.Full.ActivityStreams

/-- The 54 types of the vocabulary (Vocab Sections 2 and 3), in document order. -/
inductive Cls where
  | Object
  | Link
  | Activity
  | IntransitiveActivity
  | Collection
  | OrderedCollection
  | CollectionPage
  | OrderedCollectionPage
  | Accept
  | TentativeAccept
  | Add
  | Arrive
  | Create
  | Delete
  | Follow
  | Ignore
  | Join
  | Leave
  | Like
  | Offer
  | Invite
  | Reject
  | TentativeReject
  | Remove
  | Undo
  | Update
  | View
  | Listen
  | Read
  | Move
  | Travel
  | Announce
  | Block
  | Flag
  | Dislike
  | Question
  | Application
  | Group
  | Organization
  | Person
  | Service
  | Relationship
  | Article
  | Document
  | Audio
  | Image
  | Video
  | Note
  | Page
  | Event
  | Place
  | Mention
  | Profile
  | Tombstone
deriving DecidableEq, Repr, Inhabited

/-- The 62 properties of the vocabulary (Vocab Section 4), in document order. -/
inductive Term where
  | «id»
  | «type»
  | «actor»
  | «attachment»
  | «attributedTo»
  | «audience»
  | «bcc»
  | «bto»
  | «cc»
  | «context»
  | «current»
  | «first»
  | «generator»
  | «icon»
  | «image»
  | «inReplyTo»
  | «instrument»
  | «last»
  | «location»
  | «items»
  | «oneOf»
  | «anyOf»
  | «closed»
  | «origin»
  | «next»
  | «object»
  | «prev»
  | «preview»
  | «result»
  | «replies»
  | «tag»
  | «target»
  | «to»
  | «url»
  | «accuracy»
  | «altitude»
  | «content»
  | «name»
  | «duration»
  | «height»
  | «href»
  | «hreflang»
  | «partOf»
  | «latitude»
  | «longitude»
  | «mediaType»
  | «endTime»
  | «published»
  | «startTime»
  | «radius»
  | «rel»
  | «startIndex»
  | «summary»
  | «totalItems»
  | «units»
  | «updated»
  | «width»
  | «subject»
  | «relationship»
  | «describes»
  | «formerType»
  | «deleted»
deriving DecidableEq, Repr, Inhabited

/-- All types, in document order. -/
def allCls : List Cls := [.Object, .Link, .Activity, .IntransitiveActivity, .Collection, .OrderedCollection, .CollectionPage, .OrderedCollectionPage, .Accept, .TentativeAccept, .Add, .Arrive, .Create, .Delete, .Follow, .Ignore, .Join, .Leave, .Like, .Offer, .Invite, .Reject, .TentativeReject, .Remove, .Undo, .Update, .View, .Listen, .Read, .Move, .Travel, .Announce, .Block, .Flag, .Dislike, .Question, .Application, .Group, .Organization, .Person, .Service, .Relationship, .Article, .Document, .Audio, .Image, .Video, .Note, .Page, .Event, .Place, .Mention, .Profile, .Tombstone]
/-- All properties, in document order. -/
def allTerms : List Term := [.«id», .«type», .«actor», .«attachment», .«attributedTo», .«audience», .«bcc», .«bto», .«cc», .«context», .«current», .«first», .«generator», .«icon», .«image», .«inReplyTo», .«instrument», .«last», .«location», .«items», .«oneOf», .«anyOf», .«closed», .«origin», .«next», .«object», .«prev», .«preview», .«result», .«replies», .«tag», .«target», .«to», .«url», .«accuracy», .«altitude», .«content», .«name», .«duration», .«height», .«href», .«hreflang», .«partOf», .«latitude», .«longitude», .«mediaType», .«endTime», .«published», .«startTime», .«radius», .«rel», .«startIndex», .«summary», .«totalItems», .«units», .«updated», .«width», .«subject», .«relationship», .«describes», .«formerType», .«deleted»]

/-- The name of a type (its term in the vocabulary and its local name in the namespace). -/
def Cls.key : Cls → String
  | .Object => "Object"
  | .Link => "Link"
  | .Activity => "Activity"
  | .IntransitiveActivity => "IntransitiveActivity"
  | .Collection => "Collection"
  | .OrderedCollection => "OrderedCollection"
  | .CollectionPage => "CollectionPage"
  | .OrderedCollectionPage => "OrderedCollectionPage"
  | .Accept => "Accept"
  | .TentativeAccept => "TentativeAccept"
  | .Add => "Add"
  | .Arrive => "Arrive"
  | .Create => "Create"
  | .Delete => "Delete"
  | .Follow => "Follow"
  | .Ignore => "Ignore"
  | .Join => "Join"
  | .Leave => "Leave"
  | .Like => "Like"
  | .Offer => "Offer"
  | .Invite => "Invite"
  | .Reject => "Reject"
  | .TentativeReject => "TentativeReject"
  | .Remove => "Remove"
  | .Undo => "Undo"
  | .Update => "Update"
  | .View => "View"
  | .Listen => "Listen"
  | .Read => "Read"
  | .Move => "Move"
  | .Travel => "Travel"
  | .Announce => "Announce"
  | .Block => "Block"
  | .Flag => "Flag"
  | .Dislike => "Dislike"
  | .Question => "Question"
  | .Application => "Application"
  | .Group => "Group"
  | .Organization => "Organization"
  | .Person => "Person"
  | .Service => "Service"
  | .Relationship => "Relationship"
  | .Article => "Article"
  | .Document => "Document"
  | .Audio => "Audio"
  | .Image => "Image"
  | .Video => "Video"
  | .Note => "Note"
  | .Page => "Page"
  | .Event => "Event"
  | .Place => "Place"
  | .Mention => "Mention"
  | .Profile => "Profile"
  | .Tombstone => "Tombstone"
/-- The name of a property. -/
def Term.key : Term → String
  | .«id» => "id"
  | .«type» => "type"
  | .«actor» => "actor"
  | .«attachment» => "attachment"
  | .«attributedTo» => "attributedTo"
  | .«audience» => "audience"
  | .«bcc» => "bcc"
  | .«bto» => "bto"
  | .«cc» => "cc"
  | .«context» => "context"
  | .«current» => "current"
  | .«first» => "first"
  | .«generator» => "generator"
  | .«icon» => "icon"
  | .«image» => "image"
  | .«inReplyTo» => "inReplyTo"
  | .«instrument» => "instrument"
  | .«last» => "last"
  | .«location» => "location"
  | .«items» => "items"
  | .«oneOf» => "oneOf"
  | .«anyOf» => "anyOf"
  | .«closed» => "closed"
  | .«origin» => "origin"
  | .«next» => "next"
  | .«object» => "object"
  | .«prev» => "prev"
  | .«preview» => "preview"
  | .«result» => "result"
  | .«replies» => "replies"
  | .«tag» => "tag"
  | .«target» => "target"
  | .«to» => "to"
  | .«url» => "url"
  | .«accuracy» => "accuracy"
  | .«altitude» => "altitude"
  | .«content» => "content"
  | .«name» => "name"
  | .«duration» => "duration"
  | .«height» => "height"
  | .«href» => "href"
  | .«hreflang» => "hreflang"
  | .«partOf» => "partOf"
  | .«latitude» => "latitude"
  | .«longitude» => "longitude"
  | .«mediaType» => "mediaType"
  | .«endTime» => "endTime"
  | .«published» => "published"
  | .«startTime» => "startTime"
  | .«radius» => "radius"
  | .«rel» => "rel"
  | .«startIndex» => "startIndex"
  | .«summary» => "summary"
  | .«totalItems» => "totalItems"
  | .«units» => "units"
  | .«updated» => "updated"
  | .«width» => "width"
  | .«subject» => "subject"
  | .«relationship» => "relationship"
  | .«describes» => "describes"
  | .«formerType» => "formerType"
  | .«deleted» => "deleted"


/-- One alternative of a "Range" row (Vocab Section 4). -/
inductive RangeItem where
  /-- an instance of a vocabulary type (`Object`, `Link`, `Image`, `Collection`, `CollectionPage`) -/
  | cls (c : Cls)
  /-- `items`: "Ordered List of [Object | Link ]" -/
  | orderedList (cs : List Cls)
  /-- `xsd:anyURI` (written `anyURI` for `id` and `type`) -/
  | anyURI
  /-- `xsd:dateTime` (Vocab 1.1: in the form of Core 2.3) -/
  | dateTime
  /-- `xsd:boolean` -/
  | boolean
  /-- `xsd:float`, with the inclusive bounds written `[>= 0.0f, <= 100.0f]` -/
  | float (lo hi : Option Dec)
  /-- `xsd:string` -/
  | string
  /-- `rdf:langString` -/
  | langString
  /-- `xsd:duration` -/
  | duration
  /-- `xsd:nonNegativeInteger` -/
  | nonNegInt
  /-- "[BCP47] Language Tag" -/
  | bcp47
  /-- "MIME Media Type" -/
  | mime
  /-- "[RFC5988] or [HTML5] Link Relation" -/
  | linkRel
  /-- one of the literal strings of the `units` range, exactly as published -/
  | unitLit (s : String)
deriving DecidableEq, Repr

/-- A row group of the type tables. -/
structure ClsInfo where
  uri : String
  /-- section of the vocabulary: 2, 3.1, 3.2 or 3.3 -/
  sec : String
  /-- "Extends" -/
  ext : List Cls
  /-- "Disjoint With" -/
  disjoint : List Cls
  /-- properties named in the "Properties" row -/
  listed : List Term
  /-- "Inherits all properties from ..." -/
  inherits : List Cls
  /-- "... except object" (IntransitiveActivity) -/
  exceptProps : List Term

/-- A row group of the property table. -/
structure TermInfo where
  uri : String
  domain : List Cls
  range : List RangeItem
  /-- "Subproperty Of" -/
  subOf : List Term
  /-- "Functional": `some true` for "True", `some false` for "False", `none` when absent -/
  functional : Option Bool

/-- The type table of Vocab Sections 2 and 3: URI, "Extends", "Disjoint With", the properties listed
in "Properties", the types named in "Inherits all properties from ...", and the exception of
IntransitiveActivity ("Inherits all properties from Activity except object"). -/
def clsInfo : Cls → ClsInfo
  | .Object => { uri := "https://www.w3.org/ns/activitystreams#Object", sec := "2", ext := [], disjoint := [Cls.Link], listed := [.«attachment», .«attributedTo», .«audience», .«content», .«context», .«name», .«endTime», .«generator», .«icon», .«image», .«inReplyTo», .«location», .«preview», .«published», .«replies», .«startTime», .«summary», .«tag», .«updated», .«url», .«to», .«bto», .«cc», .«bcc», .«mediaType», .«duration»], inherits := [], exceptProps := [] }
  | .Link => { uri := "https://www.w3.org/ns/activitystreams#Link", sec := "2", ext := [], disjoint := [Cls.Object], listed := [.«href», .«rel», .«mediaType», .«name», .«hreflang», .«height», .«width», .«preview»], inherits := [], exceptProps := [] }
  | .Activity => { uri := "https://www.w3.org/ns/activitystreams#Activity", sec := "2", ext := [Cls.Object], disjoint := [], listed := [.«actor», .«object», .«target», .«result», .«origin», .«instrument»], inherits := [Cls.Object], exceptProps := [] }
  | .IntransitiveActivity => { uri := "https://www.w3.org/ns/activitystreams#IntransitiveActivity", sec := "2", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [.«object»] }
  | .Collection => { uri := "https://www.w3.org/ns/activitystreams#Collection", sec := "2", ext := [Cls.Object], disjoint := [], listed := [.«totalItems», .«current», .«first», .«last», .«items»], inherits := [Cls.Object], exceptProps := [] }
  | .OrderedCollection => { uri := "https://www.w3.org/ns/activitystreams#OrderedCollection", sec := "2", ext := [Cls.Collection], disjoint := [], listed := [], inherits := [Cls.Collection], exceptProps := [] }
  | .CollectionPage => { uri := "https://www.w3.org/ns/activitystreams#CollectionPage", sec := "2", ext := [Cls.Collection], disjoint := [], listed := [.«partOf», .«next», .«prev»], inherits := [Cls.Collection], exceptProps := [] }
  | .OrderedCollectionPage => { uri := "https://www.w3.org/ns/activitystreams#OrderedCollectionPage", sec := "2", ext := [Cls.OrderedCollection, Cls.CollectionPage], disjoint := [], listed := [.«startIndex»], inherits := [Cls.OrderedCollection, Cls.CollectionPage], exceptProps := [] }
  | .Accept => { uri := "https://www.w3.org/ns/activitystreams#Accept", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .TentativeAccept => { uri := "https://www.w3.org/ns/activitystreams#TentativeAccept", sec := "3.1", ext := [Cls.Accept], disjoint := [], listed := [], inherits := [Cls.Accept], exceptProps := [] }
  | .Add => { uri := "https://www.w3.org/ns/activitystreams#Add", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .Arrive => { uri := "https://www.w3.org/ns/activitystreams#Arrive", sec := "3.1", ext := [Cls.IntransitiveActivity], disjoint := [], listed := [], inherits := [Cls.IntransitiveActivity], exceptProps := [] }
  | .Create => { uri := "https://www.w3.org/ns/activitystreams#Create", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .Delete => { uri := "https://www.w3.org/ns/activitystreams#Delete", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .Follow => { uri := "https://www.w3.org/ns/activitystreams#Follow", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .Ignore => { uri := "https://www.w3.org/ns/activitystreams#Ignore", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .Join => { uri := "https://www.w3.org/ns/activitystreams#Join", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .Leave => { uri := "https://www.w3.org/ns/activitystreams#Leave", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .Like => { uri := "https://www.w3.org/ns/activitystreams#Like", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .Offer => { uri := "https://www.w3.org/ns/activitystreams#Offer", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .Invite => { uri := "https://www.w3.org/ns/activitystreams#Invite", sec := "3.1", ext := [Cls.Offer], disjoint := [], listed := [], inherits := [Cls.Offer], exceptProps := [] }
  | .Reject => { uri := "https://www.w3.org/ns/activitystreams#Reject", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .TentativeReject => { uri := "https://www.w3.org/ns/activitystreams#TentativeReject", sec := "3.1", ext := [Cls.Reject], disjoint := [], listed := [], inherits := [Cls.Reject], exceptProps := [] }
  | .Remove => { uri := "https://www.w3.org/ns/activitystreams#Remove", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .Undo => { uri := "https://www.w3.org/ns/activitystreams#Undo", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .Update => { uri := "https://www.w3.org/ns/activitystreams#Update", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .View => { uri := "https://www.w3.org/ns/activitystreams#View", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .Listen => { uri := "https://www.w3.org/ns/activitystreams#Listen", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .Read => { uri := "https://www.w3.org/ns/activitystreams#Read", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .Move => { uri := "https://www.w3.org/ns/activitystreams#Move", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .Travel => { uri := "https://www.w3.org/ns/activitystreams#Travel", sec := "3.1", ext := [Cls.IntransitiveActivity], disjoint := [], listed := [], inherits := [Cls.IntransitiveActivity], exceptProps := [] }
  | .Announce => { uri := "https://www.w3.org/ns/activitystreams#Announce", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .Block => { uri := "https://www.w3.org/ns/activitystreams#Block", sec := "3.1", ext := [Cls.Ignore], disjoint := [], listed := [], inherits := [Cls.Ignore], exceptProps := [] }
  | .Flag => { uri := "https://www.w3.org/ns/activitystreams#Flag", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .Dislike => { uri := "https://www.w3.org/ns/activitystreams#Dislike", sec := "3.1", ext := [Cls.Activity], disjoint := [], listed := [], inherits := [Cls.Activity], exceptProps := [] }
  | .Question => { uri := "https://www.w3.org/ns/activitystreams#Question", sec := "3.1", ext := [Cls.IntransitiveActivity], disjoint := [], listed := [.«oneOf», .«anyOf», .«closed»], inherits := [Cls.IntransitiveActivity], exceptProps := [] }
  | .Application => { uri := "https://www.w3.org/ns/activitystreams#Application", sec := "3.2", ext := [Cls.Object], disjoint := [], listed := [], inherits := [Cls.Object], exceptProps := [] }
  | .Group => { uri := "https://www.w3.org/ns/activitystreams#Group", sec := "3.2", ext := [Cls.Object], disjoint := [], listed := [], inherits := [Cls.Object], exceptProps := [] }
  | .Organization => { uri := "https://www.w3.org/ns/activitystreams#Organization", sec := "3.2", ext := [Cls.Object], disjoint := [], listed := [], inherits := [Cls.Object], exceptProps := [] }
  | .Person => { uri := "https://www.w3.org/ns/activitystreams#Person", sec := "3.2", ext := [Cls.Object], disjoint := [], listed := [], inherits := [Cls.Object], exceptProps := [] }
  | .Service => { uri := "https://www.w3.org/ns/activitystreams#Service", sec := "3.2", ext := [Cls.Object], disjoint := [], listed := [], inherits := [Cls.Object], exceptProps := [] }
  | .Relationship => { uri := "https://www.w3.org/ns/activitystreams#Relationship", sec := "3.3", ext := [Cls.Object], disjoint := [], listed := [.«subject», .«object», .«relationship»], inherits := [Cls.Object], exceptProps := [] }
  | .Article => { uri := "https://www.w3.org/ns/activitystreams#Article", sec := "3.3", ext := [Cls.Object], disjoint := [], listed := [], inherits := [Cls.Object], exceptProps := [] }
  | .Document => { uri := "https://www.w3.org/ns/activitystreams#Document", sec := "3.3", ext := [Cls.Object], disjoint := [], listed := [], inherits := [Cls.Object], exceptProps := [] }
  | .Audio => { uri := "https://www.w3.org/ns/activitystreams#Audio", sec := "3.3", ext := [Cls.Document], disjoint := [], listed := [], inherits := [Cls.Document], exceptProps := [] }
  | .Image => { uri := "https://www.w3.org/ns/activitystreams#Image", sec := "3.3", ext := [Cls.Document], disjoint := [], listed := [], inherits := [Cls.Document], exceptProps := [] }
  | .Video => { uri := "https://www.w3.org/ns/activitystreams#Video", sec := "3.3", ext := [Cls.Document], disjoint := [], listed := [], inherits := [Cls.Document], exceptProps := [] }
  | .Note => { uri := "https://www.w3.org/ns/activitystreams#Note", sec := "3.3", ext := [Cls.Object], disjoint := [], listed := [], inherits := [Cls.Object], exceptProps := [] }
  | .Page => { uri := "https://www.w3.org/ns/activitystreams#Page", sec := "3.3", ext := [Cls.Document], disjoint := [], listed := [], inherits := [Cls.Document], exceptProps := [] }
  | .Event => { uri := "https://www.w3.org/ns/activitystreams#Event", sec := "3.3", ext := [Cls.Object], disjoint := [], listed := [], inherits := [Cls.Object], exceptProps := [] }
  | .Place => { uri := "https://www.w3.org/ns/activitystreams#Place", sec := "3.3", ext := [Cls.Object], disjoint := [], listed := [.«accuracy», .«altitude», .«latitude», .«longitude», .«radius», .«units»], inherits := [Cls.Object], exceptProps := [] }
  | .Mention => { uri := "https://www.w3.org/ns/activitystreams#Mention", sec := "3.3", ext := [Cls.Link], disjoint := [], listed := [], inherits := [Cls.Link], exceptProps := [] }
  | .Profile => { uri := "https://www.w3.org/ns/activitystreams#Profile", sec := "3.3", ext := [Cls.Object], disjoint := [], listed := [.«describes»], inherits := [Cls.Object], exceptProps := [] }
  | .Tombstone => { uri := "https://www.w3.org/ns/activitystreams#Tombstone", sec := "3.3", ext := [Cls.Object], disjoint := [], listed := [.«formerType», .«deleted»], inherits := [Cls.Object], exceptProps := [] }

/-- The property table of Vocab Section 4: URI, Domain, Range, "Subproperty Of" and the
"Functional" row (`none` when the row is absent). -/
def termInfo : Term → TermInfo
  | .«id» => { uri := "@id", domain := [Cls.Object, Cls.Link], range := [.anyURI], subOf := [], functional := some true }
  | .«type» => { uri := "@type", domain := [Cls.Object, Cls.Link], range := [.anyURI], subOf := [], functional := none }
  | .«actor» => { uri := "https://www.w3.org/ns/activitystreams#actor", domain := [Cls.Activity], range := [.cls Cls.Object, .cls Cls.Link], subOf := [.«attributedTo»], functional := none }
  | .«attachment» => { uri := "https://www.w3.org/ns/activitystreams#attachment", domain := [Cls.Object], range := [.cls Cls.Object, .cls Cls.Link], subOf := [], functional := none }
  | .«attributedTo» => { uri := "https://www.w3.org/ns/activitystreams#attributedTo", domain := [Cls.Link, Cls.Object], range := [.cls Cls.Link, .cls Cls.Object], subOf := [], functional := none }
  | .«audience» => { uri := "https://www.w3.org/ns/activitystreams#audience", domain := [Cls.Object], range := [.cls Cls.Object, .cls Cls.Link], subOf := [], functional := none }
  | .«bcc» => { uri := "https://www.w3.org/ns/activitystreams#bcc", domain := [Cls.Object], range := [.cls Cls.Object, .cls Cls.Link], subOf := [], functional := none }
  | .«bto» => { uri := "https://www.w3.org/ns/activitystreams#bto", domain := [Cls.Object], range := [.cls Cls.Object, .cls Cls.Link], subOf := [], functional := none }
  | .«cc» => { uri := "https://www.w3.org/ns/activitystreams#cc", domain := [Cls.Object], range := [.cls Cls.Object, .cls Cls.Link], subOf := [], functional := none }
  | .«context» => { uri := "https://www.w3.org/ns/activitystreams#context", domain := [Cls.Object], range := [.cls Cls.Object, .cls Cls.Link], subOf := [], functional := none }
  | .«current» => { uri := "https://www.w3.org/ns/activitystreams#current", domain := [Cls.Collection], range := [.cls Cls.CollectionPage, .cls Cls.Link], subOf := [], functional := some true }
  | .«first» => { uri := "https://www.w3.org/ns/activitystreams#first", domain := [Cls.Collection], range := [.cls Cls.CollectionPage, .cls Cls.Link], subOf := [], functional := some true }
  | .«generator» => { uri := "https://www.w3.org/ns/activitystreams#generator", domain := [Cls.Object], range := [.cls Cls.Object, .cls Cls.Link], subOf := [], functional := none }
  | .«icon» => { uri := "https://www.w3.org/ns/activitystreams#icon", domain := [Cls.Object], range := [.cls Cls.Image, .cls Cls.Link], subOf := [], functional := none }
  | .«image» => { uri := "https://www.w3.org/ns/activitystreams#image", domain := [Cls.Object], range := [.cls Cls.Image, .cls Cls.Link], subOf := [], functional := none }
  | .«inReplyTo» => { uri := "https://www.w3.org/ns/activitystreams#inReplyTo", domain := [Cls.Object], range := [.cls Cls.Object, .cls Cls.Link], subOf := [], functional := none }
  | .«instrument» => { uri := "https://www.w3.org/ns/activitystreams#instrument", domain := [Cls.Activity], range := [.cls Cls.Object, .cls Cls.Link], subOf := [], functional := none }
  | .«last» => { uri := "https://www.w3.org/ns/activitystreams#last", domain := [Cls.Collection], range := [.cls Cls.CollectionPage, .cls Cls.Link], subOf := [], functional := some true }
  | .«location» => { uri := "https://www.w3.org/ns/activitystreams#location", domain := [Cls.Object], range := [.cls Cls.Object, .cls Cls.Link], subOf := [], functional := none }
  | .«items» => { uri := "https://www.w3.org/ns/activitystreams#items", domain := [Cls.Collection], range := [.cls Cls.Object, .cls Cls.Link, .orderedList [Cls.Object, Cls.Link]], subOf := [], functional := none }
  | .«oneOf» => { uri := "https://www.w3.org/ns/activitystreams#oneOf", domain := [Cls.Question], range := [.cls Cls.Object, .cls Cls.Link], subOf := [], functional := none }
  | .«anyOf» => { uri := "https://www.w3.org/ns/activitystreams#anyOf", domain := [Cls.Question], range := [.cls Cls.Object, .cls Cls.Link], subOf := [], functional := none }
  | .«closed» => { uri := "https://www.w3.org/ns/activitystreams#closed", domain := [Cls.Question], range := [.cls Cls.Object, .cls Cls.Link, .dateTime, .boolean], subOf := [], functional := none }
  | .«origin» => { uri := "https://www.w3.org/ns/activitystreams#origin", domain := [Cls.Activity], range := [.cls Cls.Object, .cls Cls.Link], subOf := [], functional := none }
  | .«next» => { uri := "https://www.w3.org/ns/activitystreams#next", domain := [Cls.CollectionPage], range := [.cls Cls.CollectionPage, .cls Cls.Link], subOf := [], functional := some true }
  | .«object» => { uri := "https://www.w3.org/ns/activitystreams#object", domain := [Cls.Activity, Cls.Relationship], range := [.cls Cls.Object, .cls Cls.Link], subOf := [], functional := none }
  | .«prev» => { uri := "https://www.w3.org/ns/activitystreams#prev", domain := [Cls.CollectionPage], range := [.cls Cls.CollectionPage, .cls Cls.Link], subOf := [], functional := some true }
  | .«preview» => { uri := "https://www.w3.org/ns/activitystreams#preview", domain := [Cls.Link, Cls.Object], range := [.cls Cls.Link, .cls Cls.Object], subOf := [], functional := none }
  | .«result» => { uri := "https://www.w3.org/ns/activitystreams#result", domain := [Cls.Activity], range := [.cls Cls.Object, .cls Cls.Link], subOf := [], functional := none }
  | .«replies» => { uri := "https://www.w3.org/ns/activitystreams#replies", domain := [Cls.Object], range := [.cls Cls.Collection], subOf := [], functional := some true }
  | .«tag» => { uri := "https://www.w3.org/ns/activitystreams#tag", domain := [Cls.Object], range := [.cls Cls.Object, .cls Cls.Link], subOf := [], functional := none }
  | .«target» => { uri := "https://www.w3.org/ns/activitystreams#target", domain := [Cls.Activity], range := [.cls Cls.Object, .cls Cls.Link], subOf := [], functional := none }
  | .«to» => { uri := "https://www.w3.org/ns/activitystreams#to", domain := [Cls.Object], range := [.cls Cls.Object, .cls Cls.Link], subOf := [], functional := none }
  | .«url» => { uri := "https://www.w3.org/ns/activitystreams#url", domain := [Cls.Object], range := [.anyURI, .cls Cls.Link], subOf := [], functional := none }
  | .«accuracy» => { uri := "https://www.w3.org/ns/activitystreams#accuracy", domain := [Cls.Place], range := [.float (some ⟨0, 1⟩) (some ⟨1000, 1⟩)], subOf := [], functional := some true }
  | .«altitude» => { uri := "https://www.w3.org/ns/activitystreams#altitude", domain := [Cls.Object], range := [.float none none], subOf := [], functional := some true }
  | .«content» => { uri := "https://www.w3.org/ns/activitystreams#content", domain := [Cls.Object], range := [.string, .langString], subOf := [], functional := none }
  | .«name» => { uri := "https://www.w3.org/ns/activitystreams#name", domain := [Cls.Object, Cls.Link], range := [.string, .langString], subOf := [], functional := none }
  | .«duration» => { uri := "https://www.w3.org/ns/activitystreams#duration", domain := [Cls.Object], range := [.duration], subOf := [], functional := some true }
  | .«height» => { uri := "https://www.w3.org/ns/activitystreams#height", domain := [Cls.Link], range := [.nonNegInt], subOf := [], functional := some true }
  | .«href» => { uri := "https://www.w3.org/ns/activitystreams#href", domain := [Cls.Link], range := [.anyURI], subOf := [], functional := some true }
  | .«hreflang» => { uri := "https://www.w3.org/ns/activitystreams#hreflang", domain := [Cls.Link], range := [.bcp47], subOf := [], functional := some true }
  | .«partOf» => { uri := "https://www.w3.org/ns/activitystreams#partOf", domain := [Cls.CollectionPage], range := [.cls Cls.Link, .cls Cls.Collection], subOf := [], functional := some true }
  | .«latitude» => { uri := "https://www.w3.org/ns/activitystreams#latitude", domain := [Cls.Place], range := [.float none none], subOf := [], functional := some true }
  | .«longitude» => { uri := "https://www.w3.org/ns/activitystreams#longitude", domain := [Cls.Place], range := [.float none none], subOf := [], functional := some true }
  | .«mediaType» => { uri := "https://www.w3.org/ns/activitystreams#mediaType", domain := [Cls.Link, Cls.Object], range := [.mime], subOf := [], functional := some true }
  | .«endTime» => { uri := "https://www.w3.org/ns/activitystreams#endTime", domain := [Cls.Object], range := [.dateTime], subOf := [], functional := some true }
  | .«published» => { uri := "https://www.w3.org/ns/activitystreams#published", domain := [Cls.Object], range := [.dateTime], subOf := [], functional := some true }
  | .«startTime» => { uri := "https://www.w3.org/ns/activitystreams#startTime", domain := [Cls.Object], range := [.dateTime], subOf := [], functional := some true }
  | .«radius» => { uri := "https://www.w3.org/ns/activitystreams#radius", domain := [Cls.Place], range := [.float (some ⟨0, 1⟩) none], subOf := [], functional := some true }
  | .«rel» => { uri := "https://www.w3.org/ns/activitystreams#rel", domain := [Cls.Link], range := [.linkRel], subOf := [], functional := none }
  | .«startIndex» => { uri := "https://www.w3.org/ns/activitystreams#startIndex", domain := [Cls.OrderedCollectionPage], range := [.nonNegInt], subOf := [], functional := some true }
  | .«summary» => { uri := "https://www.w3.org/ns/activitystreams#summary", domain := [Cls.Object], range := [.string, .langString], subOf := [], functional := none }
  | .«totalItems» => { uri := "https://www.w3.org/ns/activitystreams#totalItems", domain := [Cls.Collection], range := [.nonNegInt], subOf := [], functional := some true }
  | .«units» => { uri := "https://www.w3.org/ns/activitystreams#units", domain := [Cls.Place], range := [.unitLit "cm", .unitLit " feet", .unitLit " inches", .unitLit " km", .unitLit " m", .unitLit " miles", .anyURI], subOf := [], functional := some true }
  | .«updated» => { uri := "https://www.w3.org/ns/activitystreams#updated", domain := [Cls.Object], range := [.dateTime], subOf := [], functional := some true }
  | .«width» => { uri := "https://www.w3.org/ns/activitystreams#width", domain := [Cls.Link], range := [.nonNegInt], subOf := [], functional := some true }
  | .«subject» => { uri := "https://www.w3.org/ns/activitystreams#subject", domain := [Cls.Relationship], range := [.cls Cls.Link, .cls Cls.Object], subOf := [], functional := some true }
  | .«relationship» => { uri := "https://www.w3.org/ns/activitystreams#relationship", domain := [Cls.Relationship], range := [.cls Cls.Object], subOf := [], functional := none }
  | .«describes» => { uri := "https://www.w3.org/ns/activitystreams#describes", domain := [Cls.Profile], range := [.cls Cls.Object], subOf := [], functional := some true }
  | .«formerType» => { uri := "https://www.w3.org/ns/activitystreams#formerType", domain := [Cls.Tombstone], range := [.cls Cls.Object], subOf := [], functional := some false }
  | .«deleted» => { uri := "https://www.w3.org/ns/activitystreams#deleted", domain := [Cls.Tombstone], range := [.dateTime], subOf := [], functional := some true }

/-! ## Derived relations -/

/-- The namespace (Vocab 2: "Base URI: https://www.w3.org/ns/activitystreams#"). -/
def asNs : String := "https://www.w3.org/ns/activitystreams#"

/-- Reflexive-transitive "Extends" closure, with fuel (the hierarchy has depth 4; fuel 8 is
ample, see `supers_fuel_enough`). -/
def supersN : Nat → Cls → List Cls
  | 0, c => [c]
  | n + 1, c => c :: (clsInfo c).ext.flatMap (supersN n)

/-- All super-types of a type, the type included. -/
def supers (c : Cls) : List Cls := supersN 8 c

/-- `a` is `b` or extends it (directly or indirectly). -/
def subClassOf (a b : Cls) : Bool := (supers a).contains b

/-- Vocab 4: "Properties marked as being "Functional" can have only one value." -/
def Term.functional (t : Term) : Bool := (termInfo t).functional == some true

/-- Reflexive-transitive "Subproperty Of" closure (depth 1 in the vocabulary; fuel 4). -/
def superTermsN : Nat → Term → List Term
  | 0, t => [t]
  | n + 1, t => t :: (termInfo t).subOf.flatMap (superTermsN n)

/-- All super-properties, the property included. -/
def superTerms (t : Term) : List Term := superTermsN 4 t

/-- The properties of a type by the "Properties" rows: the listed properties and those of the
types it inherits from, minus the exceptions. -/
def listedPropsN : Nat → Cls → List Term
  | 0, c => (clsInfo c).listed
  | n + 1, c =>
    let i := clsInfo c
    (i.listed ++ i.inherits.flatMap (listedPropsN n)).filter (fun t => !i.exceptProps.contains t)

/-- The properties a type has by its "Properties" row and inheritance. -/
def listedProps (c : Cls) : List Term := listedPropsN 8 c

/-- Vocab 4: the property applies to the type by its "Domain" row (some domain type is a
super-type). -/
def domainApplies (c : Cls) (t : Term) : Bool := (termInfo t).domain.any (subClassOf c)

/-- Two types are disjoint when a super-type of one is declared "Disjoint With" a super-type of
the other (Vocab 2: Object "Disjoint With: Link"; Core 4.2 "the Link and Object types are
disjoint from one another"). -/
def disjointCls (a b : Cls) : Bool :=
  (supers a).any (fun x => (supers b).any (fun y => (clsInfo x).disjoint.contains y))

/-- Look a type up by its name. -/
def Cls.ofName (s : String) : Option Cls := allCls.find? (fun c => c.key == s)

/-- Look a property up by its name. -/
def Term.ofName (s : String) : Option Term := allTerms.find? (fun t => t.key == s)

/-- A type is a Link type (Core 4: "any of the types ... are defined as extensions of Link"). -/
def Cls.isLinkType (c : Cls) : Bool := subClassOf c .Link

/-! ## The lists of the Core document (Core 4 to 4.6.1) -/

/-- Core 4: "The core types include: Object, Link, Activity, IntransitiveActivity, Collection,
OrderedCollection, CollectionPage, and OrderedCollectionPage." -/
def coreTypes : List Cls :=
  [.Object, .Link, .Activity, .IntransitiveActivity, .Collection, .OrderedCollection,
   .CollectionPage, .OrderedCollectionPage]

/-- Core 4.1: the common properties of Object (JSON terms, natural language map forms included). -/
def core41ObjectTerms : List String :=
  ["attachment", "attributedTo", "audience", "content", "context", "contentMap", "name", "nameMap",
   "endTime", "generator", "icon", "image", "inReplyTo", "location", "preview", "published",
   "replies", "startTime", "summary", "summaryMap", "tag", "updated", "url", "to", "bto", "cc",
   "bcc", "mediaType", "duration"]

/-- Core 4.2: "The target URI of the Link is expressed using the required href property. In
addition, all Link instances share the following common set of optional properties ...: id |
name | hreflang | mediaType | rel | height | width". -/
def core42LinkTerms : List String := ["href", "id", "name", "hreflang", "mediaType", "rel", "height", "width"]

/-- Errata (Core 4.2): "The full list should be: id | name | nameMap | hreflang | mediaType | rel |
height | width | preview | attributedTo" (plus the required `href`). -/
def core42LinkTermsErrata : List String :=
  ["href", "id", "name", "nameMap", "hreflang", "mediaType", "rel", "height", "width", "preview",
   "attributedTo"]

/-- Core 4.3: "five specific types of Actors: Application | Group | Organization | Person |
Service". -/
def actorTypes : List Cls := [.Application, .Group, .Organization, .Person, .Service]

/-- Core 4.4: Activity properties "actor | object | target | origin | result | instrument". -/
def core44ActivityTerms : List Term := [.actor, .object, .target, .origin, .result, .instrument]

/-- Core 4.6: Collection properties "items | totalItems | first | last | current". -/
def core46CollectionTerms : List Term := [.items, .totalItems, .first, .last, .current]

/-- Core 4.6.1: CollectionPage properties "partOf | next | prev"; OrderedCollectionPage adds
`startIndex`. -/
def core461PageTerms : List Term := [.partOf, .next, .prev]

/-- Errata (Vocab `units`): "The correct range is: "cm" | "feet" | "inches" | "km" | "m" | "miles" |
xsd:anyURI". -/
def unitsErrata : List RangeItem :=
  [.unitLit "cm", .unitLit "feet", .unitLit "inches", .unitLit "km", .unitLit "m", .unitLit "miles",
   .anyURI]

/-- The `units` literals in force for checking (the errata reading; the published table has a
leading space on five of them, see `VocabChecks.units_published_spaces`). -/
def unitLits : List String := ["cm", "feet", "inches", "km", "m", "miles"]

end Owl2Verify.SemWeb.Full.ActivityStreams
