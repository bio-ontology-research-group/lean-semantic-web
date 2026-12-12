import Owl2Verify.SemWeb.Full.DcTerms.Core

/-!
  Owl2Verify.SemWeb.Full.DcTerms.HtmlOther
  DCMI Metadata Terms, DCMI Recommendation, identifier
  http://dublincore.org/specifications/dublin-core/dcmi-terms/2020-01-20/ : the term tables of Sections 4 to 8, as data.
  Generated from the saved HTML page by a script (scratch directory, scripts/gen_dc.py) that
  reads the table cells of each term; one `TermRecord` per term, fields as printed (URIs of
  other terms as prefixed names, see `Core`).  Section numbers are those of the document.
-/

namespace Owl2Verify.SemWeb.Full.DcTerms
open V

/-! ## Section 4: Vocabulary Encoding Schemes (9 terms) -/

/-- Section 4 (Vocabulary Encoding Schemes): `DCMIType`, "DCMI Type Vocabulary". -/
def v_DCMIType : TermRecord :=
  { sec := 4, name := "DCMIType",
    iri := dcterms_DCMIType, uri := "http://purl.org/dc/terms/DCMIType",
    label := "DCMI Type Vocabulary",
    definition := "The set of classes specified by the DCMI Type Vocabulary, used to categorize the nature or genre of the resource.",
    typeOfTerm := .ves,
    see := [u_purl_org_dc_dcmitype] }

/-- Section 4 (Vocabulary Encoding Schemes): `DDC`, "DDC". -/
def v_DDC : TermRecord :=
  { sec := 4, name := "DDC",
    iri := dcterms_DDC, uri := "http://purl.org/dc/terms/DDC",
    label := "DDC",
    definition := "The set of conceptual resources specified by the Dewey Decimal Classification.",
    typeOfTerm := .ves,
    see := [u_www_oclc_org_dewey] }

/-- Section 4 (Vocabulary Encoding Schemes): `IMT`, "IMT". -/
def v_IMT : TermRecord :=
  { sec := 4, name := "IMT",
    iri := dcterms_IMT, uri := "http://purl.org/dc/terms/IMT",
    label := "IMT",
    definition := "The set of media types specified by the Internet Assigned Numbers Authority.",
    typeOfTerm := .ves,
    see := [u_www_iana_org_assignments_media_types] }

/-- Section 4 (Vocabulary Encoding Schemes): `LCC`, "LCC". -/
def v_LCC : TermRecord :=
  { sec := 4, name := "LCC",
    iri := dcterms_LCC, uri := "http://purl.org/dc/terms/LCC",
    label := "LCC",
    definition := "The set of conceptual resources specified by the Library of Congress Classification.",
    typeOfTerm := .ves,
    see := [u_lcweb_loc_gov_catdir_cpso_lcco_lcco_html] }

/-- Section 4 (Vocabulary Encoding Schemes): `LCSH`, "LCSH". -/
def v_LCSH : TermRecord :=
  { sec := 4, name := "LCSH",
    iri := dcterms_LCSH, uri := "http://purl.org/dc/terms/LCSH",
    label := "LCSH",
    definition := "The set of labeled concepts specified by the Library of Congress Subject Headings.",
    typeOfTerm := .ves }

/-- Section 4 (Vocabulary Encoding Schemes): `MESH`, "MeSH". -/
def v_MESH : TermRecord :=
  { sec := 4, name := "MESH",
    iri := dcterms_MESH, uri := "http://purl.org/dc/terms/MESH",
    label := "MeSH",
    definition := "The set of labeled concepts specified by the Medical Subject Headings.",
    typeOfTerm := .ves,
    see := [u_www_nlm_nih_gov_mesh_meshhome_html] }

/-- Section 4 (Vocabulary Encoding Schemes): `NLM`, "NLM". -/
def v_NLM : TermRecord :=
  { sec := 4, name := "NLM",
    iri := dcterms_NLM, uri := "http://purl.org/dc/terms/NLM",
    label := "NLM",
    definition := "The set of conceptual resources specified by the National Library of Medicine Classification.",
    typeOfTerm := .ves,
    see := [u_wwwcf_nlm_nih_gov_class] }

/-- Section 4 (Vocabulary Encoding Schemes): `TGN`, "TGN". -/
def v_TGN : TermRecord :=
  { sec := 4, name := "TGN",
    iri := dcterms_TGN, uri := "http://purl.org/dc/terms/TGN",
    label := "TGN",
    definition := "The set of places specified by the Getty Thesaurus of Geographic Names.",
    typeOfTerm := .ves,
    see := [u_www_getty_edu_research_tools_vocabulary_tgn_index_html] }

/-- Section 4 (Vocabulary Encoding Schemes): `UDC`, "UDC". -/
def v_UDC : TermRecord :=
  { sec := 4, name := "UDC",
    iri := dcterms_UDC, uri := "http://purl.org/dc/terms/UDC",
    label := "UDC",
    definition := "The set of conceptual resources specified by the Universal Decimal Classification.",
    typeOfTerm := .ves,
    see := [u_www_udcc_org] }

/-- All terms of Section 4, in document order. -/
def section4Terms : List TermRecord :=
  [v_DCMIType,
   v_DDC,
   v_IMT,
   v_LCC,
   v_LCSH,
   v_MESH,
   v_NLM,
   v_TGN,
   v_UDC]

/-! ## Section 5: Syntax Encoding Schemes (12 terms) -/

/-- Section 5 (Syntax Encoding Schemes): `Box`, "DCMI Box". -/
def s_Box : TermRecord :=
  { sec := 5, name := "Box",
    iri := dcterms_Box, uri := "http://purl.org/dc/terms/Box",
    label := "DCMI Box",
    definition := "The set of regions in space defined by their geographic coordinates according to the DCMI Box Encoding Scheme.",
    typeOfTerm := .datatype,
    see := [u_www_dublincore_org_specifications_dublin_core_dcmi_box] }

/-- Section 5 (Syntax Encoding Schemes): `ISO3166`, "ISO 3166". -/
def s_ISO3166 : TermRecord :=
  { sec := 5, name := "ISO3166",
    iri := dcterms_ISO3166, uri := "http://purl.org/dc/terms/ISO3166",
    label := "ISO 3166",
    definition := "The set of codes listed in ISO 3166-1 for the representation of names of countries.",
    typeOfTerm := .datatype,
    see := [u_www_iso_org_iso_en_prods_services_iso3166ma_02iso_3166_code_lists_list_en1_html] }

/-- Section 5 (Syntax Encoding Schemes): `ISO639-2`, "ISO 639-2". -/
def s_ISO639_2 : TermRecord :=
  { sec := 5, name := "ISO639-2",
    iri := dcterms_ISO639_2, uri := "http://purl.org/dc/terms/ISO639-2",
    label := "ISO 639-2",
    definition := "The three-letter alphabetic codes listed in ISO639-2 for the representation of names of languages.",
    typeOfTerm := .datatype,
    see := [u_lcweb_loc_gov_standards_iso639_2_langhome_html] }

/-- Section 5 (Syntax Encoding Schemes): `ISO639-3`, "ISO 639-3". -/
def s_ISO639_3 : TermRecord :=
  { sec := 5, name := "ISO639-3",
    iri := dcterms_ISO639_3, uri := "http://purl.org/dc/terms/ISO639-3",
    label := "ISO 639-3",
    definition := "The set of three-letter codes listed in ISO 639-3 for the representation of names of languages.",
    typeOfTerm := .datatype,
    see := [u_www_sil_org_iso639_3] }

/-- Section 5 (Syntax Encoding Schemes): `Period`, "DCMI Period". -/
def s_Period : TermRecord :=
  { sec := 5, name := "Period",
    iri := dcterms_Period, uri := "http://purl.org/dc/terms/Period",
    label := "DCMI Period",
    definition := "The set of time intervals defined by their limits according to the DCMI Period Encoding Scheme.",
    typeOfTerm := .datatype,
    see := [u_www_dublincore_org_specifications_dublin_core_dcmi_period] }

/-- Section 5 (Syntax Encoding Schemes): `Point`, "DCMI Point". -/
def s_Point : TermRecord :=
  { sec := 5, name := "Point",
    iri := dcterms_Point, uri := "http://purl.org/dc/terms/Point",
    label := "DCMI Point",
    definition := "The set of points in space defined by their geographic coordinates according to the DCMI Point Encoding Scheme.",
    typeOfTerm := .datatype,
    see := [u_www_dublincore_org_specifications_dublin_core_dcmi_point] }

/-- Section 5 (Syntax Encoding Schemes): `RFC1766`, "RFC 1766". -/
def s_RFC1766 : TermRecord :=
  { sec := 5, name := "RFC1766",
    iri := dcterms_RFC1766, uri := "http://purl.org/dc/terms/RFC1766",
    label := "RFC 1766",
    definition := "The set of tags, constructed according to RFC 1766, for the identification of languages.",
    typeOfTerm := .datatype,
    see := [u_www_ietf_org_rfc_rfc1766_txt] }

/-- Section 5 (Syntax Encoding Schemes): `RFC3066`, "RFC 3066". -/
def s_RFC3066 : TermRecord :=
  { sec := 5, name := "RFC3066",
    iri := dcterms_RFC3066, uri := "http://purl.org/dc/terms/RFC3066",
    label := "RFC 3066",
    definition := "The set of tags constructed according to RFC 3066 for the identification of languages.",
    typeOfTerm := .datatype,
    comment := some "RFC 3066 has been obsoleted by RFC 4646.",
    see := [u_www_ietf_org_rfc_rfc3066_txt] }

/-- Section 5 (Syntax Encoding Schemes): `RFC4646`, "RFC 4646". -/
def s_RFC4646 : TermRecord :=
  { sec := 5, name := "RFC4646",
    iri := dcterms_RFC4646, uri := "http://purl.org/dc/terms/RFC4646",
    label := "RFC 4646",
    definition := "The set of tags constructed according to RFC 4646 for the identification of languages.",
    typeOfTerm := .datatype,
    comment := some "RFC 4646 obsoletes RFC 3066.",
    see := [u_www_ietf_org_rfc_rfc4646_txt] }

/-- Section 5 (Syntax Encoding Schemes): `RFC5646`, "RFC 5646". -/
def s_RFC5646 : TermRecord :=
  { sec := 5, name := "RFC5646",
    iri := dcterms_RFC5646, uri := "http://purl.org/dc/terms/RFC5646",
    label := "RFC 5646",
    definition := "The set of tags constructed according to RFC 5646 for the identification of languages.",
    typeOfTerm := .datatype,
    comment := some "RFC 5646 obsoletes RFC 4646.",
    see := [u_www_ietf_org_rfc_rfc5646_txt] }

/-- Section 5 (Syntax Encoding Schemes): `URI`, "URI". -/
def s_URI : TermRecord :=
  { sec := 5, name := "URI",
    iri := dcterms_URI, uri := "http://purl.org/dc/terms/URI",
    label := "URI",
    definition := "The set of identifiers constructed according to the generic syntax for Uniform Resource Identifiers as specified by the Internet Engineering Task Force.",
    typeOfTerm := .datatype,
    see := [u_www_ietf_org_rfc_rfc3986_txt] }

/-- Section 5 (Syntax Encoding Schemes): `W3CDTF`, "W3C-DTF". -/
def s_W3CDTF : TermRecord :=
  { sec := 5, name := "W3CDTF",
    iri := dcterms_W3CDTF, uri := "http://purl.org/dc/terms/W3CDTF",
    label := "W3C-DTF",
    definition := "The set of dates and times constructed according to the W3C Date and Time Formats Specification.",
    typeOfTerm := .datatype,
    see := [u_www_w3_org_TR_NOTE_datetime] }

/-- All terms of Section 5, in document order. -/
def section5Terms : List TermRecord :=
  [s_Box,
   s_ISO3166,
   s_ISO639_2,
   s_ISO639_3,
   s_Period,
   s_Point,
   s_RFC1766,
   s_RFC3066,
   s_RFC4646,
   s_RFC5646,
   s_URI,
   s_W3CDTF]

/-! ## Section 6: Classes (22 terms) -/

/-- Section 6 (Classes): `Agent`, "Agent". -/
def c_Agent : TermRecord :=
  { sec := 6, name := "Agent",
    iri := dcterms_Agent, uri := "http://purl.org/dc/terms/Agent",
    label := "Agent",
    definition := "A resource that acts or has the power to act.",
    typeOfTerm := .cls,
    instanceOf := [dcterms_AgentClass] }

/-- Section 6 (Classes): `AgentClass`, "Agent Class". -/
def c_AgentClass : TermRecord :=
  { sec := 6, name := "AgentClass",
    iri := dcterms_AgentClass, uri := "http://purl.org/dc/terms/AgentClass",
    label := "Agent Class",
    definition := "A group of agents.",
    typeOfTerm := .cls,
    subClassOf := [rdfs_Class] }

/-- Section 6 (Classes): `BibliographicResource`, "Bibliographic Resource". -/
def c_BibliographicResource : TermRecord :=
  { sec := 6, name := "BibliographicResource",
    iri := dcterms_BibliographicResource, uri := "http://purl.org/dc/terms/BibliographicResource",
    label := "Bibliographic Resource",
    definition := "A book, article, or other documentary resource.",
    typeOfTerm := .cls }

/-- Section 6 (Classes): `FileFormat`, "File Format". -/
def c_FileFormat : TermRecord :=
  { sec := 6, name := "FileFormat",
    iri := dcterms_FileFormat, uri := "http://purl.org/dc/terms/FileFormat",
    label := "File Format",
    definition := "A digital resource format.",
    typeOfTerm := .cls,
    subClassOf := [dcterms_MediaType] }

/-- Section 6 (Classes): `Frequency`, "Frequency". -/
def c_Frequency : TermRecord :=
  { sec := 6, name := "Frequency",
    iri := dcterms_Frequency, uri := "http://purl.org/dc/terms/Frequency",
    label := "Frequency",
    definition := "A rate at which something recurs.",
    typeOfTerm := .cls }

/-- Section 6 (Classes): `Jurisdiction`, "Jurisdiction". -/
def c_Jurisdiction : TermRecord :=
  { sec := 6, name := "Jurisdiction",
    iri := dcterms_Jurisdiction, uri := "http://purl.org/dc/terms/Jurisdiction",
    label := "Jurisdiction",
    definition := "The extent or range of judicial, law enforcement, or other authority.",
    typeOfTerm := .cls,
    subClassOf := [dcterms_LocationPeriodOrJurisdiction] }

/-- Section 6 (Classes): `LicenseDocument`, "License Document". -/
def c_LicenseDocument : TermRecord :=
  { sec := 6, name := "LicenseDocument",
    iri := dcterms_LicenseDocument, uri := "http://purl.org/dc/terms/LicenseDocument",
    label := "License Document",
    definition := "A legal document giving official permission to do something with a resource.",
    typeOfTerm := .cls,
    subClassOf := [dcterms_RightsStatement] }

/-- Section 6 (Classes): `LinguisticSystem`, "Linguistic System". -/
def c_LinguisticSystem : TermRecord :=
  { sec := 6, name := "LinguisticSystem",
    iri := dcterms_LinguisticSystem, uri := "http://purl.org/dc/terms/LinguisticSystem",
    label := "Linguistic System",
    definition := "A system of signs, symbols, sounds, gestures, or rules used in communication.",
    typeOfTerm := .cls,
    comment := some "Written, spoken, sign, and computer languages are linguistic systems." }

/-- Section 6 (Classes): `Location`, "Location". -/
def c_Location : TermRecord :=
  { sec := 6, name := "Location",
    iri := dcterms_Location, uri := "http://purl.org/dc/terms/Location",
    label := "Location",
    definition := "A spatial region or named place.",
    typeOfTerm := .cls,
    subClassOf := [dcterms_LocationPeriodOrJurisdiction] }

/-- Section 6 (Classes): `LocationPeriodOrJurisdiction`, "Location, Period, or Jurisdiction". -/
def c_LocationPeriodOrJurisdiction : TermRecord :=
  { sec := 6, name := "LocationPeriodOrJurisdiction",
    iri := dcterms_LocationPeriodOrJurisdiction, uri := "http://purl.org/dc/terms/LocationPeriodOrJurisdiction",
    label := "Location, Period, or Jurisdiction",
    definition := "A location, period of time, or jurisdiction.",
    typeOfTerm := .cls }

/-- Section 6 (Classes): `MediaType`, "Media Type". -/
def c_MediaType : TermRecord :=
  { sec := 6, name := "MediaType",
    iri := dcterms_MediaType, uri := "http://purl.org/dc/terms/MediaType",
    label := "Media Type",
    definition := "A file format or physical medium.",
    typeOfTerm := .cls,
    subClassOf := [dcterms_MediaTypeOrExtent] }

/-- Section 6 (Classes): `MediaTypeOrExtent`, "Media Type or Extent". -/
def c_MediaTypeOrExtent : TermRecord :=
  { sec := 6, name := "MediaTypeOrExtent",
    iri := dcterms_MediaTypeOrExtent, uri := "http://purl.org/dc/terms/MediaTypeOrExtent",
    label := "Media Type or Extent",
    definition := "A media type or extent.",
    typeOfTerm := .cls }

/-- Section 6 (Classes): `MethodOfAccrual`, "Method of Accrual". -/
def c_MethodOfAccrual : TermRecord :=
  { sec := 6, name := "MethodOfAccrual",
    iri := dcterms_MethodOfAccrual, uri := "http://purl.org/dc/terms/MethodOfAccrual",
    label := "Method of Accrual",
    definition := "A method by which resources are added to a collection.",
    typeOfTerm := .cls }

/-- Section 6 (Classes): `MethodOfInstruction`, "Method of Instruction". -/
def c_MethodOfInstruction : TermRecord :=
  { sec := 6, name := "MethodOfInstruction",
    iri := dcterms_MethodOfInstruction, uri := "http://purl.org/dc/terms/MethodOfInstruction",
    label := "Method of Instruction",
    definition := "A process that is used to engender knowledge, attitudes, and skills.",
    typeOfTerm := .cls }

/-- Section 6 (Classes): `PeriodOfTime`, "Period of Time". -/
def c_PeriodOfTime : TermRecord :=
  { sec := 6, name := "PeriodOfTime",
    iri := dcterms_PeriodOfTime, uri := "http://purl.org/dc/terms/PeriodOfTime",
    label := "Period of Time",
    definition := "An interval of time that is named or defined by its start and end dates.",
    typeOfTerm := .cls,
    subClassOf := [dcterms_LocationPeriodOrJurisdiction] }

/-- Section 6 (Classes): `PhysicalMedium`, "Physical Medium". -/
def c_PhysicalMedium : TermRecord :=
  { sec := 6, name := "PhysicalMedium",
    iri := dcterms_PhysicalMedium, uri := "http://purl.org/dc/terms/PhysicalMedium",
    label := "Physical Medium",
    definition := "A physical material or carrier.",
    typeOfTerm := .cls,
    comment := some "Examples include paper, canvas, or DVD.",
    subClassOf := [dcterms_MediaType] }

/-- Section 6 (Classes): `PhysicalResource`, "Physical Resource". -/
def c_PhysicalResource : TermRecord :=
  { sec := 6, name := "PhysicalResource",
    iri := dcterms_PhysicalResource, uri := "http://purl.org/dc/terms/PhysicalResource",
    label := "Physical Resource",
    definition := "A material thing.",
    typeOfTerm := .cls }

/-- Section 6 (Classes): `Policy`, "Policy". -/
def c_Policy : TermRecord :=
  { sec := 6, name := "Policy",
    iri := dcterms_Policy, uri := "http://purl.org/dc/terms/Policy",
    label := "Policy",
    definition := "A plan or course of action by an authority, intended to influence and determine decisions, actions, and other matters.",
    typeOfTerm := .cls }

/-- Section 6 (Classes): `ProvenanceStatement`, "Provenance Statement". -/
def c_ProvenanceStatement : TermRecord :=
  { sec := 6, name := "ProvenanceStatement",
    iri := dcterms_ProvenanceStatement, uri := "http://purl.org/dc/terms/ProvenanceStatement",
    label := "Provenance Statement",
    definition := "Any changes in ownership and custody of a resource since its creation that are significant for its authenticity, integrity, and interpretation.",
    typeOfTerm := .cls }

/-- Section 6 (Classes): `RightsStatement`, "Rights Statement". -/
def c_RightsStatement : TermRecord :=
  { sec := 6, name := "RightsStatement",
    iri := dcterms_RightsStatement, uri := "http://purl.org/dc/terms/RightsStatement",
    label := "Rights Statement",
    definition := "A statement about the intellectual property rights (IPR) held in or over a resource, a legal document giving official permission to do something with a resource, or a statement about access rights.",
    typeOfTerm := .cls }

/-- Section 6 (Classes): `SizeOrDuration`, "Size or Duration". -/
def c_SizeOrDuration : TermRecord :=
  { sec := 6, name := "SizeOrDuration",
    iri := dcterms_SizeOrDuration, uri := "http://purl.org/dc/terms/SizeOrDuration",
    label := "Size or Duration",
    definition := "A dimension or extent, or a time taken to play or execute.",
    typeOfTerm := .cls,
    comment := some "Examples include a number of pages, a specification of length, width, and breadth, or a period in hours, minutes, and seconds.",
    subClassOf := [dcterms_MediaTypeOrExtent] }

/-- Section 6 (Classes): `Standard`, "Standard". -/
def c_Standard : TermRecord :=
  { sec := 6, name := "Standard",
    iri := dcterms_Standard, uri := "http://purl.org/dc/terms/Standard",
    label := "Standard",
    definition := "A reference point against which other things can be evaluated or compared.",
    typeOfTerm := .cls }

/-- All terms of Section 6, in document order. -/
def section6Terms : List TermRecord :=
  [c_Agent,
   c_AgentClass,
   c_BibliographicResource,
   c_FileFormat,
   c_Frequency,
   c_Jurisdiction,
   c_LicenseDocument,
   c_LinguisticSystem,
   c_Location,
   c_LocationPeriodOrJurisdiction,
   c_MediaType,
   c_MediaTypeOrExtent,
   c_MethodOfAccrual,
   c_MethodOfInstruction,
   c_PeriodOfTime,
   c_PhysicalMedium,
   c_PhysicalResource,
   c_Policy,
   c_ProvenanceStatement,
   c_RightsStatement,
   c_SizeOrDuration,
   c_Standard]

/-! ## Section 7: DCMI Type Vocabulary (12 terms) -/

/-- Section 7 (DCMI Type Vocabulary): `Collection`, "Collection". -/
def ty_Collection : TermRecord :=
  { sec := 7, name := "Collection",
    iri := dcmitype_Collection, uri := "http://purl.org/dc/dcmitype/Collection",
    label := "Collection",
    definition := "An aggregation of resources.",
    typeOfTerm := .cls,
    comment := some "A collection is described as a group; its parts may also be separately described.",
    memberOf := [dcterms_DCMIType] }

/-- Section 7 (DCMI Type Vocabulary): `Dataset`, "Dataset". -/
def ty_Dataset : TermRecord :=
  { sec := 7, name := "Dataset",
    iri := dcmitype_Dataset, uri := "http://purl.org/dc/dcmitype/Dataset",
    label := "Dataset",
    definition := "Data encoded in a defined structure.",
    typeOfTerm := .cls,
    comment := some "Examples include lists, tables, and databases. A dataset may be useful for direct machine processing.",
    memberOf := [dcterms_DCMIType] }

/-- Section 7 (DCMI Type Vocabulary): `Event`, "Event". -/
def ty_Event : TermRecord :=
  { sec := 7, name := "Event",
    iri := dcmitype_Event, uri := "http://purl.org/dc/dcmitype/Event",
    label := "Event",
    definition := "A non-persistent, time-based occurrence.",
    typeOfTerm := .cls,
    comment := some "Metadata for an event provides descriptive information that is the basis for discovery of the purpose, location, duration, and responsible agents associated with an event. Examples include an exhibition, webcast, conference, workshop, open day, performance, battle, trial, wedding, tea party, conflagration.",
    memberOf := [dcterms_DCMIType] }

/-- Section 7 (DCMI Type Vocabulary): `Image`, "Image". -/
def ty_Image : TermRecord :=
  { sec := 7, name := "Image",
    iri := dcmitype_Image, uri := "http://purl.org/dc/dcmitype/Image",
    label := "Image",
    definition := "A visual representation other than text.",
    typeOfTerm := .cls,
    comment := some "Examples include images and photographs of physical objects, paintings, prints, drawings, other images and graphics, animations and moving pictures, film, diagrams, maps, musical notation. Note that Image may include both electronic and physical representations.",
    memberOf := [dcterms_DCMIType] }

/-- Section 7 (DCMI Type Vocabulary): `InteractiveResource`, "Interactive Resource". -/
def ty_InteractiveResource : TermRecord :=
  { sec := 7, name := "InteractiveResource",
    iri := dcmitype_InteractiveResource, uri := "http://purl.org/dc/dcmitype/InteractiveResource",
    label := "Interactive Resource",
    definition := "A resource requiring interaction from the user to be understood, executed, or experienced.",
    typeOfTerm := .cls,
    comment := some "Examples include forms on Web pages, applets, multimedia learning objects, chat services, or virtual reality environments.",
    memberOf := [dcterms_DCMIType] }

/-- Section 7 (DCMI Type Vocabulary): `MovingImage`, "Moving Image". -/
def ty_MovingImage : TermRecord :=
  { sec := 7, name := "MovingImage",
    iri := dcmitype_MovingImage, uri := "http://purl.org/dc/dcmitype/MovingImage",
    label := "Moving Image",
    definition := "A series of visual representations imparting an impression of motion when shown in succession.",
    typeOfTerm := .cls,
    comment := some "Examples include animations, movies, television programs, videos, zoetropes, or visual output from a simulation. Instances of the type Moving Image must also be describable as instances of the broader type Image.",
    memberOf := [dcterms_DCMIType],
    subClassOf := [dcmitype_Image] }

/-- Section 7 (DCMI Type Vocabulary): `PhysicalObject`, "Physical Object". -/
def ty_PhysicalObject : TermRecord :=
  { sec := 7, name := "PhysicalObject",
    iri := dcmitype_PhysicalObject, uri := "http://purl.org/dc/dcmitype/PhysicalObject",
    label := "Physical Object",
    definition := "An inanimate, three-dimensional object or substance.",
    typeOfTerm := .cls,
    comment := some "Note that digital representations of, or surrogates for, these objects should use Image, Text or one of the other types.",
    memberOf := [dcterms_DCMIType] }

/-- Section 7 (DCMI Type Vocabulary): `Service`, "Service". -/
def ty_Service : TermRecord :=
  { sec := 7, name := "Service",
    iri := dcmitype_Service, uri := "http://purl.org/dc/dcmitype/Service",
    label := "Service",
    definition := "A system that provides one or more functions.",
    typeOfTerm := .cls,
    comment := some "Examples include a photocopying service, a banking service, an authentication service, interlibrary loans, a Z39.50 or Web server.",
    memberOf := [dcterms_DCMIType] }

/-- Section 7 (DCMI Type Vocabulary): `Software`, "Software". -/
def ty_Software : TermRecord :=
  { sec := 7, name := "Software",
    iri := dcmitype_Software, uri := "http://purl.org/dc/dcmitype/Software",
    label := "Software",
    definition := "A computer program in source or compiled form.",
    typeOfTerm := .cls,
    comment := some "Examples include a C source file, MS-Windows .exe executable, or Perl script.",
    memberOf := [dcterms_DCMIType] }

/-- Section 7 (DCMI Type Vocabulary): `Sound`, "Sound". -/
def ty_Sound : TermRecord :=
  { sec := 7, name := "Sound",
    iri := dcmitype_Sound, uri := "http://purl.org/dc/dcmitype/Sound",
    label := "Sound",
    definition := "A resource primarily intended to be heard.",
    typeOfTerm := .cls,
    comment := some "Examples include a music playback file format, an audio compact disc, and recorded speech or sounds.",
    memberOf := [dcterms_DCMIType] }

/-- Section 7 (DCMI Type Vocabulary): `StillImage`, "Still Image". -/
def ty_StillImage : TermRecord :=
  { sec := 7, name := "StillImage",
    iri := dcmitype_StillImage, uri := "http://purl.org/dc/dcmitype/StillImage",
    label := "Still Image",
    definition := "A static visual representation.",
    typeOfTerm := .cls,
    comment := some "Examples include paintings, drawings, graphic designs, plans and maps. Recommended best practice is to assign the type Text to images of textual materials. Instances of the type Still Image must also be describable as instances of the broader type Image.",
    memberOf := [dcterms_DCMIType],
    subClassOf := [dcmitype_Image] }

/-- Section 7 (DCMI Type Vocabulary): `Text`, "Text". -/
def ty_Text : TermRecord :=
  { sec := 7, name := "Text",
    iri := dcmitype_Text, uri := "http://purl.org/dc/dcmitype/Text",
    label := "Text",
    definition := "A resource consisting primarily of words for reading.",
    typeOfTerm := .cls,
    comment := some "Examples include books, letters, dissertations, poems, newspapers, articles, archives of mailing lists. Note that facsimiles or images of texts are still of the genre Text.",
    memberOf := [dcterms_DCMIType] }

/-- All terms of Section 7, in document order. -/
def section7Terms : List TermRecord :=
  [ty_Collection,
   ty_Dataset,
   ty_Event,
   ty_Image,
   ty_InteractiveResource,
   ty_MovingImage,
   ty_PhysicalObject,
   ty_Service,
   ty_Software,
   ty_Sound,
   ty_StillImage,
   ty_Text]

/-! ## Section 8: Terms for vocabulary description (4 terms) -/

/-- Section 8 (Terms for vocabulary description): `domainIncludes`, "Domain Includes". -/
def am_domainIncludes : TermRecord :=
  { sec := 8, name := "domainIncludes",
    iri := dcam_domainIncludes, uri := "http://purl.org/dc/dcam/domainIncludes",
    label := "Domain Includes",
    definition := "A suggested class for subjects of this property.",
    typeOfTerm := .property }

/-- Section 8 (Terms for vocabulary description): `memberOf`, "Member Of". -/
def am_memberOf : TermRecord :=
  { sec := 8, name := "memberOf",
    iri := dcam_memberOf, uri := "http://purl.org/dc/dcam/memberOf",
    label := "Member Of",
    definition := "A relationship between a resource and a vocabulary encoding scheme which indicates that the resource is a member of a set.",
    typeOfTerm := .property,
    see := [u_www_dublincore_org_specifications_dublin_core_2007_06_04_abstract_model],
    hasRange := [dcam_VocabularyEncodingScheme] }

/-- Section 8 (Terms for vocabulary description): `rangeIncludes`, "Range Includes". -/
def am_rangeIncludes : TermRecord :=
  { sec := 8, name := "rangeIncludes",
    iri := dcam_rangeIncludes, uri := "http://purl.org/dc/dcam/rangeIncludes",
    label := "Range Includes",
    definition := "A suggested class for values of this property.",
    typeOfTerm := .property }

/-- Section 8 (Terms for vocabulary description): `VocabularyEncodingScheme`, "Vocabulary Encoding Scheme". -/
def am_VocabularyEncodingScheme : TermRecord :=
  { sec := 8, name := "VocabularyEncodingScheme",
    iri := dcam_VocabularyEncodingScheme, uri := "http://purl.org/dc/dcam/VocabularyEncodingScheme",
    label := "Vocabulary Encoding Scheme",
    definition := "An enumerated set of resources.",
    typeOfTerm := .cls,
    see := [u_www_dublincore_org_specifications_dublin_core_2007_06_04_abstract_model] }

/-- All terms of Section 8, in document order. -/
def section8Terms : List TermRecord :=
  [am_domainIncludes,
   am_memberOf,
   am_rangeIncludes,
   am_VocabularyEncodingScheme]

end Owl2Verify.SemWeb.Full.DcTerms
