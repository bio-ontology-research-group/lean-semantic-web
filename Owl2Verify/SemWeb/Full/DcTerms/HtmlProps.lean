import Owl2Verify.SemWeb.Full.DcTerms.Core

/-!
  Owl2Verify.SemWeb.Full.DcTerms.HtmlProps
  DCMI Metadata Terms, DCMI Recommendation, identifier
  http://dublincore.org/specifications/dublin-core/dcmi-terms/2020-01-20/ : the term tables of Sections 2 and 3, as data.
  Generated from the saved HTML page by a script (scratch directory, scripts/gen_dc.py) that
  reads the table cells of each term; one `TermRecord` per term, fields as printed (URIs of
  other terms as prefixed names, see `Core`).  Section numbers are those of the document.
-/

namespace Owl2Verify.SemWeb.Full.DcTerms
open V

/-! ## Section 2: Properties in the /terms/ namespace (55 terms) -/

/-- Section 2 (Properties in the /terms/ namespace): `abstract`, "Abstract". -/
def t_abstract : TermRecord :=
  { sec := 2, name := "abstract",
    iri := dcterms_abstract, uri := "http://purl.org/dc/terms/abstract",
    label := "Abstract",
    definition := "A summary of the resource.",
    typeOfTerm := .property,
    subPropertyOf := [dc_description, dcterms_description] }

/-- Section 2 (Properties in the /terms/ namespace): `accessRights`, "Access Rights". -/
def t_accessRights : TermRecord :=
  { sec := 2, name := "accessRights",
    iri := dcterms_accessRights, uri := "http://purl.org/dc/terms/accessRights",
    label := "Access Rights",
    definition := "Information about who access the resource or an indication of its security status.",
    typeOfTerm := .property,
    comment := some "Access Rights may include information regarding access or restrictions based on privacy, security, or other policies.",
    subPropertyOf := [dc_rights, dcterms_rights],
    rangeIncludes := [dcterms_RightsStatement] }

/-- Section 2 (Properties in the /terms/ namespace): `accrualMethod`, "Accrual Method". -/
def t_accrualMethod : TermRecord :=
  { sec := 2, name := "accrualMethod",
    iri := dcterms_accrualMethod, uri := "http://purl.org/dc/terms/accrualMethod",
    label := "Accrual Method",
    definition := "The method by which items are added to a collection.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to use a value from the Collection Description Accrual Method Vocabulary [DCMI-ACCRUALMETHOD].",
    rangeIncludes := [dcterms_MethodOfAccrual],
    hasDomain := [dcmitype_Collection] }

/-- Section 2 (Properties in the /terms/ namespace): `accrualPeriodicity`, "Accrual Periodicity". -/
def t_accrualPeriodicity : TermRecord :=
  { sec := 2, name := "accrualPeriodicity",
    iri := dcterms_accrualPeriodicity, uri := "http://purl.org/dc/terms/accrualPeriodicity",
    label := "Accrual Periodicity",
    definition := "The frequency with which items are added to a collection.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to use a value from the Collection Description Frequency Vocabulary [DCMI-COLLFREQ].",
    rangeIncludes := [dcterms_Frequency],
    hasDomain := [dcmitype_Collection] }

/-- Section 2 (Properties in the /terms/ namespace): `accrualPolicy`, "Accrual Policy". -/
def t_accrualPolicy : TermRecord :=
  { sec := 2, name := "accrualPolicy",
    iri := dcterms_accrualPolicy, uri := "http://purl.org/dc/terms/accrualPolicy",
    label := "Accrual Policy",
    definition := "The policy governing the addition of items to a collection.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to use a value from the Collection Description Accrual Policy Vocabulary [DCMI-ACCRUALPOLICY].",
    rangeIncludes := [dcterms_Policy],
    hasDomain := [dcmitype_Collection] }

/-- Section 2 (Properties in the /terms/ namespace): `alternative`, "Alternative Title". -/
def t_alternative : TermRecord :=
  { sec := 2, name := "alternative",
    iri := dcterms_alternative, uri := "http://purl.org/dc/terms/alternative",
    label := "Alternative Title",
    definition := "An alternative name for the resource.",
    typeOfTerm := .property,
    comment := some "The distinction between titles and alternative titles is application-specific.",
    subPropertyOf := [dc_title, dcterms_title],
    hasRange := [rdfs_Literal] }

/-- Section 2 (Properties in the /terms/ namespace): `audience`, "Audience". -/
def t_audience : TermRecord :=
  { sec := 2, name := "audience",
    iri := dcterms_audience, uri := "http://purl.org/dc/terms/audience",
    label := "Audience",
    definition := "A class of agents for whom the resource is intended or useful.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to use this property with non-literal values from a vocabulary of audience types.",
    rangeIncludes := [dcterms_AgentClass] }

/-- Section 2 (Properties in the /terms/ namespace): `available`, "Date Available". -/
def t_available : TermRecord :=
  { sec := 2, name := "available",
    iri := dcterms_available, uri := "http://purl.org/dc/terms/available",
    label := "Date Available",
    definition := "Date that the resource became or will become available.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to describe the date, date/time, or period of time as recommended for the property Date, of which this is a subproperty.",
    subPropertyOf := [dc_date, dcterms_date],
    hasRange := [rdfs_Literal] }

/-- Section 2 (Properties in the /terms/ namespace): `bibliographicCitation`, "Bibliographic Citation". -/
def t_bibliographicCitation : TermRecord :=
  { sec := 2, name := "bibliographicCitation",
    iri := dcterms_bibliographicCitation, uri := "http://purl.org/dc/terms/bibliographicCitation",
    label := "Bibliographic Citation",
    definition := "A bibliographic reference for the resource.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to include sufficient bibliographic detail to identify the resource as unambiguously as possible.",
    subPropertyOf := [dc_identifier, dcterms_identifier],
    hasRange := [rdfs_Literal] }

/-- Section 2 (Properties in the /terms/ namespace): `conformsTo`, "Conforms To". -/
def t_conformsTo : TermRecord :=
  { sec := 2, name := "conformsTo",
    iri := dcterms_conformsTo, uri := "http://purl.org/dc/terms/conformsTo",
    label := "Conforms To",
    definition := "An established standard to which the described resource conforms.",
    typeOfTerm := .property,
    subPropertyOf := [dc_relation, dcterms_relation],
    rangeIncludes := [dcterms_Standard] }

/-- Section 2 (Properties in the /terms/ namespace): `contributor`, "Contributor". -/
def t_contributor : TermRecord :=
  { sec := 2, name := "contributor",
    iri := dcterms_contributor, uri := "http://purl.org/dc/terms/contributor",
    label := "Contributor",
    definition := "An entity responsible for making contributions to the resource.",
    typeOfTerm := .property,
    comment := some "The guidelines for using names of persons or organizations as creators apply to contributors.",
    subPropertyOf := [dc_contributor],
    rangeIncludes := [dcterms_Agent] }

/-- Section 2 (Properties in the /terms/ namespace): `coverage`, "Coverage". -/
def t_coverage : TermRecord :=
  { sec := 2, name := "coverage",
    iri := dcterms_coverage, uri := "http://purl.org/dc/terms/coverage",
    label := "Coverage",
    definition := "The spatial or temporal topic of the resource, spatial applicability of the resource, or jurisdiction under which the resource is relevant.",
    typeOfTerm := .property,
    comment := some "Spatial topic and spatial applicability may be a named place or a location specified by its geographic coordinates. Temporal topic may be a named period, date, or date range. A jurisdiction may be a named administrative entity or a geographic place to which the resource applies. Recommended practice is to use a controlled vocabulary such as the Getty Thesaurus of Geographic Names [TGN]. Where appropriate, named places or time periods may be used in preference to numeric identifiers such as sets of coordinates or date ranges. Because coverage is so broadly defined, it is preferable to use the more specific subproperties Temporal Coverage and Spatial Coverage.",
    subPropertyOf := [dc_coverage],
    rangeIncludes := [dcterms_Location, dcterms_Period, dcterms_Jurisdiction] }

/-- Section 2 (Properties in the /terms/ namespace): `created`, "Date Created". -/
def t_created : TermRecord :=
  { sec := 2, name := "created",
    iri := dcterms_created, uri := "http://purl.org/dc/terms/created",
    label := "Date Created",
    definition := "Date of creation of the resource.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to describe the date, date/time, or period of time as recommended for the property Date, of which this is a subproperty.",
    subPropertyOf := [dc_date, dcterms_date],
    hasRange := [rdfs_Literal] }

/-- Section 2 (Properties in the /terms/ namespace): `creator`, "Creator". -/
def t_creator : TermRecord :=
  { sec := 2, name := "creator",
    iri := dcterms_creator, uri := "http://purl.org/dc/terms/creator",
    label := "Creator",
    definition := "An entity responsible for making the resource.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to identify the creator with a URI. If this is not possible or feasible, a literal value that identifies the creator may be provided.",
    subPropertyOf := [dc_creator, dcterms_contributor],
    rangeIncludes := [dcterms_Agent],
    equivalentProperty := [foaf_maker] }

/-- Section 2 (Properties in the /terms/ namespace): `date`, "Date". -/
def t_date : TermRecord :=
  { sec := 2, name := "date",
    iri := dcterms_date, uri := "http://purl.org/dc/terms/date",
    label := "Date",
    definition := "A point or period of time associated with an event in the lifecycle of the resource.",
    typeOfTerm := .property,
    comment := some "Date may be used to express temporal information at any level of granularity. Recommended practice is to express the date, date/time, or period of time according to ISO 8601-1 [ISO 8601-1] or a published profile of the ISO standard, such as the W3C Note on Date and Time Formats [W3CDTF] or the Extended Date/Time Format Specification [EDTF]. If the full date is unknown, month and year (YYYY-MM) or just year (YYYY) may be used. Date ranges may be specified using ISO 8601 period of time specification in which start and end dates are separated by a '/' (slash) character. Either the start or end date may be missing.",
    subPropertyOf := [dc_date],
    hasRange := [rdfs_Literal] }

/-- Section 2 (Properties in the /terms/ namespace): `dateAccepted`, "Date Accepted". -/
def t_dateAccepted : TermRecord :=
  { sec := 2, name := "dateAccepted",
    iri := dcterms_dateAccepted, uri := "http://purl.org/dc/terms/dateAccepted",
    label := "Date Accepted",
    definition := "Date of acceptance of the resource.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to describe the date, date/time, or period of time as recommended for the property Date, of which this is a subproperty. Examples of resources to which a date of acceptance may be relevant are a thesis (accepted by a university department) or an article (accepted by a journal).",
    subPropertyOf := [dc_date, dcterms_date],
    hasRange := [rdfs_Literal] }

/-- Section 2 (Properties in the /terms/ namespace): `dateCopyrighted`, "Date Copyrighted". -/
def t_dateCopyrighted : TermRecord :=
  { sec := 2, name := "dateCopyrighted",
    iri := dcterms_dateCopyrighted, uri := "http://purl.org/dc/terms/dateCopyrighted",
    label := "Date Copyrighted",
    definition := "Date of copyright of the resource.",
    typeOfTerm := .property,
    comment := some "Typically a year. Recommended practice is to describe the date, date/time, or period of time as recommended for the property Date, of which this is a subproperty.",
    subPropertyOf := [dc_date, dcterms_date],
    hasRange := [rdfs_Literal] }

/-- Section 2 (Properties in the /terms/ namespace): `dateSubmitted`, "Date Submitted". -/
def t_dateSubmitted : TermRecord :=
  { sec := 2, name := "dateSubmitted",
    iri := dcterms_dateSubmitted, uri := "http://purl.org/dc/terms/dateSubmitted",
    label := "Date Submitted",
    definition := "Date of submission of the resource.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to describe the date, date/time, or period of time as recommended for the property Date, of which this is a subproperty. Examples of resources to which a 'Date Submitted' may be relevant include a thesis (submitted to a university department) or an article (submitted to a journal).",
    subPropertyOf := [dc_date, dcterms_date],
    hasRange := [rdfs_Literal] }

/-- Section 2 (Properties in the /terms/ namespace): `description`, "Description". -/
def t_description : TermRecord :=
  { sec := 2, name := "description",
    iri := dcterms_description, uri := "http://purl.org/dc/terms/description",
    label := "Description",
    definition := "An account of the resource.",
    typeOfTerm := .property,
    comment := some "Description may include but is not limited to: an abstract, a table of contents, a graphical representation, or a free-text account of the resource.",
    subPropertyOf := [dc_description] }

/-- Section 2 (Properties in the /terms/ namespace): `educationLevel`, "Audience Education Level". -/
def t_educationLevel : TermRecord :=
  { sec := 2, name := "educationLevel",
    iri := dcterms_educationLevel, uri := "http://purl.org/dc/terms/educationLevel",
    label := "Audience Education Level",
    definition := "A class of agents, defined in terms of progression through an educational or training context, for which the described resource is intended.",
    typeOfTerm := .property,
    subPropertyOf := [dcterms_audience],
    rangeIncludes := [dcterms_AgentClass] }

/-- Section 2 (Properties in the /terms/ namespace): `extent`, "Extent". -/
def t_extent : TermRecord :=
  { sec := 2, name := "extent",
    iri := dcterms_extent, uri := "http://purl.org/dc/terms/extent",
    label := "Extent",
    definition := "The size or duration of the resource.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to specify the file size in megabytes and duration in ISO 8601 format.",
    subPropertyOf := [dc_format, dcterms_format],
    rangeIncludes := [dcterms_SizeOrDuration] }

/-- Section 2 (Properties in the /terms/ namespace): `format`, "Format". -/
def t_format : TermRecord :=
  { sec := 2, name := "format",
    iri := dcterms_format, uri := "http://purl.org/dc/terms/format",
    label := "Format",
    definition := "The file format, physical medium, or dimensions of the resource.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to use a controlled vocabulary where available. For example, for file formats one could use the list of Internet Media Types [MIME]. Examples of dimensions include size and duration.",
    subPropertyOf := [dc_format],
    rangeIncludes := [dcterms_MediaType, dcterms_Extent] }

/-- Section 2 (Properties in the /terms/ namespace): `hasFormat`, "Has Format". -/
def t_hasFormat : TermRecord :=
  { sec := 2, name := "hasFormat",
    iri := dcterms_hasFormat, uri := "http://purl.org/dc/terms/hasFormat",
    label := "Has Format",
    definition := "A related resource that is substantially the same as the pre-existing described resource, but in another format.",
    typeOfTerm := .property,
    comment := some "This property is intended to be used with non-literal values. This property is an inverse property of Is Format Of.",
    subPropertyOf := [dc_relation, dcterms_relation] }

/-- Section 2 (Properties in the /terms/ namespace): `hasPart`, "Has Part". -/
def t_hasPart : TermRecord :=
  { sec := 2, name := "hasPart",
    iri := dcterms_hasPart, uri := "http://purl.org/dc/terms/hasPart",
    label := "Has Part",
    definition := "A related resource that is included either physically or logically in the described resource.",
    typeOfTerm := .property,
    comment := some "This property is intended to be used with non-literal values. This property is an inverse property of Is Part Of.",
    subPropertyOf := [dc_relation, dcterms_relation] }

/-- Section 2 (Properties in the /terms/ namespace): `hasVersion`, "Has Version". -/
def t_hasVersion : TermRecord :=
  { sec := 2, name := "hasVersion",
    iri := dcterms_hasVersion, uri := "http://purl.org/dc/terms/hasVersion",
    label := "Has Version",
    definition := "A related resource that is a version, edition, or adaptation of the described resource.",
    typeOfTerm := .property,
    comment := some "Changes in version imply substantive changes in content rather than differences in format. This property is intended to be used with non-literal values. This property is an inverse property of Is Version Of.",
    subPropertyOf := [dc_relation, dcterms_relation] }

/-- Section 2 (Properties in the /terms/ namespace): `identifier`, "Identifier". -/
def t_identifier : TermRecord :=
  { sec := 2, name := "identifier",
    iri := dcterms_identifier, uri := "http://purl.org/dc/terms/identifier",
    label := "Identifier",
    definition := "An unambiguous reference to the resource within a given context.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to identify the resource by means of a string conforming to an identification system. Examples include International Standard Book Number (ISBN), Digital Object Identifier (DOI), and Uniform Resource Name (URN). Persistent identifiers should be provided as HTTP URIs.",
    subPropertyOf := [dc_identifier],
    hasRange := [rdfs_Literal] }

/-- Section 2 (Properties in the /terms/ namespace): `instructionalMethod`, "Instructional Method". -/
def t_instructionalMethod : TermRecord :=
  { sec := 2, name := "instructionalMethod",
    iri := dcterms_instructionalMethod, uri := "http://purl.org/dc/terms/instructionalMethod",
    label := "Instructional Method",
    definition := "A process, used to engender knowledge, attitudes and skills, that the described resource is designed to support.",
    typeOfTerm := .property,
    comment := some "Instructional Method typically includes ways of presenting instructional materials or conducting instructional activities, patterns of learner-to-learner and learner-to-instructor interactions, and mechanisms by which group and individual levels of learning are measured. Instructional methods include all aspects of the instruction and learning processes from planning and implementation through evaluation and feedback.",
    rangeIncludes := [dcterms_MethodOfInstruction] }

/-- Section 2 (Properties in the /terms/ namespace): `isFormatOf`, "Is Format Of". -/
def t_isFormatOf : TermRecord :=
  { sec := 2, name := "isFormatOf",
    iri := dcterms_isFormatOf, uri := "http://purl.org/dc/terms/isFormatOf",
    label := "Is Format Of",
    definition := "A pre-existing related resource that is substantially the same as the described resource, but in another format.",
    typeOfTerm := .property,
    comment := some "This property is intended to be used with non-literal values. This property is an inverse property of Has Format.",
    subPropertyOf := [dc_relation, dcterms_relation] }

/-- Section 2 (Properties in the /terms/ namespace): `isPartOf`, "Is Part Of". -/
def t_isPartOf : TermRecord :=
  { sec := 2, name := "isPartOf",
    iri := dcterms_isPartOf, uri := "http://purl.org/dc/terms/isPartOf",
    label := "Is Part Of",
    definition := "A related resource in which the described resource is physically or logically included.",
    typeOfTerm := .property,
    comment := some "This property is intended to be used with non-literal values. This property is an inverse property of Has Part.",
    subPropertyOf := [dc_relation, dcterms_relation] }

/-- Section 2 (Properties in the /terms/ namespace): `isReferencedBy`, "Is Referenced By". -/
def t_isReferencedBy : TermRecord :=
  { sec := 2, name := "isReferencedBy",
    iri := dcterms_isReferencedBy, uri := "http://purl.org/dc/terms/isReferencedBy",
    label := "Is Referenced By",
    definition := "A related resource that references, cites, or otherwise points to the described resource.",
    typeOfTerm := .property,
    comment := some "This property is intended to be used with non-literal values. This property is an inverse property of References.",
    subPropertyOf := [dc_relation, dcterms_relation] }

/-- Section 2 (Properties in the /terms/ namespace): `isReplacedBy`, "Is Replaced By". -/
def t_isReplacedBy : TermRecord :=
  { sec := 2, name := "isReplacedBy",
    iri := dcterms_isReplacedBy, uri := "http://purl.org/dc/terms/isReplacedBy",
    label := "Is Replaced By",
    definition := "A related resource that supplants, displaces, or supersedes the described resource.",
    typeOfTerm := .property,
    comment := some "This property is intended to be used with non-literal values. This property is an inverse property of Replaces.",
    subPropertyOf := [dc_relation, dcterms_relation] }

/-- Section 2 (Properties in the /terms/ namespace): `isRequiredBy`, "Is Required By". -/
def t_isRequiredBy : TermRecord :=
  { sec := 2, name := "isRequiredBy",
    iri := dcterms_isRequiredBy, uri := "http://purl.org/dc/terms/isRequiredBy",
    label := "Is Required By",
    definition := "A related resource that requires the described resource to support its function, delivery, or coherence.",
    typeOfTerm := .property,
    comment := some "This property is intended to be used with non-literal values. This property is an inverse property of Requires.",
    subPropertyOf := [dc_relation, dcterms_relation] }

/-- Section 2 (Properties in the /terms/ namespace): `issued`, "Date Issued". -/
def t_issued : TermRecord :=
  { sec := 2, name := "issued",
    iri := dcterms_issued, uri := "http://purl.org/dc/terms/issued",
    label := "Date Issued",
    definition := "Date of formal issuance of the resource.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to describe the date, date/time, or period of time as recommended for the property Date, of which this is a subproperty.",
    subPropertyOf := [dc_date, dcterms_date],
    hasRange := [rdfs_Literal] }

/-- Section 2 (Properties in the /terms/ namespace): `isVersionOf`, "Is Version Of". -/
def t_isVersionOf : TermRecord :=
  { sec := 2, name := "isVersionOf",
    iri := dcterms_isVersionOf, uri := "http://purl.org/dc/terms/isVersionOf",
    label := "Is Version Of",
    definition := "A related resource of which the described resource is a version, edition, or adaptation.",
    typeOfTerm := .property,
    comment := some "Changes in version imply substantive changes in content rather than differences in format. This property is intended to be used with non-literal values. This property is an inverse property of Has Version.",
    subPropertyOf := [dc_relation, dcterms_relation] }

/-- Section 2 (Properties in the /terms/ namespace): `language`, "Language". -/
def t_language : TermRecord :=
  { sec := 2, name := "language",
    iri := dcterms_language, uri := "http://purl.org/dc/terms/language",
    label := "Language",
    definition := "A language of the resource.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to use either a non-literal value representing a language from a controlled vocabulary such as ISO 639-2 or ISO 639-3, or a literal value consisting of an IETF Best Current Practice 47 [IETF-BCP47] language tag.",
    subPropertyOf := [dc_language],
    rangeIncludes := [dcterms_LinguisticSystem] }

/-- Section 2 (Properties in the /terms/ namespace): `license`, "License". -/
def t_license : TermRecord :=
  { sec := 2, name := "license",
    iri := dcterms_license, uri := "http://purl.org/dc/terms/license",
    label := "License",
    definition := "A legal document giving official permission to do something with the resource.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to identify the license document with a URI. If this is not possible or feasible, a literal value that identifies the license may be provided.",
    subPropertyOf := [dc_rights, dcterms_rights],
    rangeIncludes := [dcterms_LicenseDocument] }

/-- Section 2 (Properties in the /terms/ namespace): `mediator`, "Mediator". -/
def t_mediator : TermRecord :=
  { sec := 2, name := "mediator",
    iri := dcterms_mediator, uri := "http://purl.org/dc/terms/mediator",
    label := "Mediator",
    definition := "An entity that mediates access to the resource.",
    typeOfTerm := .property,
    comment := some "In an educational context, a mediator might be a parent, teacher, teaching assistant, or care-giver.",
    subPropertyOf := [dcterms_audience],
    rangeIncludes := [dcterms_AgentClass] }

/-- Section 2 (Properties in the /terms/ namespace): `medium`, "Medium". -/
def t_medium : TermRecord :=
  { sec := 2, name := "medium",
    iri := dcterms_medium, uri := "http://purl.org/dc/terms/medium",
    label := "Medium",
    definition := "The material or physical carrier of the resource.",
    typeOfTerm := .property,
    subPropertyOf := [dc_format, dcterms_format],
    rangeIncludes := [dcterms_PhysicalMedium],
    domainIncludes := [dcterms_PhysicalResource] }

/-- Section 2 (Properties in the /terms/ namespace): `modified`, "Date Modified". -/
def t_modified : TermRecord :=
  { sec := 2, name := "modified",
    iri := dcterms_modified, uri := "http://purl.org/dc/terms/modified",
    label := "Date Modified",
    definition := "Date on which the resource was changed.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to describe the date, date/time, or period of time as recommended for the property Date, of which this is a subproperty.",
    subPropertyOf := [dc_date, dcterms_date],
    hasRange := [rdfs_Literal] }

/-- Section 2 (Properties in the /terms/ namespace): `provenance`, "Provenance". -/
def t_provenance : TermRecord :=
  { sec := 2, name := "provenance",
    iri := dcterms_provenance, uri := "http://purl.org/dc/terms/provenance",
    label := "Provenance",
    definition := "A statement of any changes in ownership and custody of the resource since its creation that are significant for its authenticity, integrity, and interpretation.",
    typeOfTerm := .property,
    comment := some "The statement may include a description of any changes successive custodians made to the resource.",
    rangeIncludes := [dcterms_ProvenanceStatement] }

/-- Section 2 (Properties in the /terms/ namespace): `publisher`, "Publisher". -/
def t_publisher : TermRecord :=
  { sec := 2, name := "publisher",
    iri := dcterms_publisher, uri := "http://purl.org/dc/terms/publisher",
    label := "Publisher",
    definition := "An entity responsible for making the resource available.",
    typeOfTerm := .property,
    subPropertyOf := [dc_publisher],
    rangeIncludes := [dcterms_Agent] }

/-- Section 2 (Properties in the /terms/ namespace): `references`, "References". -/
def t_references : TermRecord :=
  { sec := 2, name := "references",
    iri := dcterms_references, uri := "http://purl.org/dc/terms/references",
    label := "References",
    definition := "A related resource that is referenced, cited, or otherwise pointed to by the described resource.",
    typeOfTerm := .property,
    comment := some "This property is intended to be used with non-literal values. This property is an inverse property of Is Referenced By.",
    subPropertyOf := [dc_relation, dcterms_relation] }

/-- Section 2 (Properties in the /terms/ namespace): `relation`, "Relation". -/
def t_relation : TermRecord :=
  { sec := 2, name := "relation",
    iri := dcterms_relation, uri := "http://purl.org/dc/terms/relation",
    label := "Relation",
    definition := "A related resource.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to identify the related resource by means of a URI. If this is not possible or feasible, a string conforming to a formal identification system may be provided.",
    subPropertyOf := [dc_relation] }

/-- Section 2 (Properties in the /terms/ namespace): `replaces`, "Replaces". -/
def t_replaces : TermRecord :=
  { sec := 2, name := "replaces",
    iri := dcterms_replaces, uri := "http://purl.org/dc/terms/replaces",
    label := "Replaces",
    definition := "A related resource that is supplanted, displaced, or superseded by the described resource.",
    typeOfTerm := .property,
    comment := some "This property is intended to be used with non-literal values. This property is an inverse property of Is Replaced By.",
    subPropertyOf := [dc_relation, dcterms_relation] }

/-- Section 2 (Properties in the /terms/ namespace): `requires`, "Requires". -/
def t_requires : TermRecord :=
  { sec := 2, name := "requires",
    iri := dcterms_requires, uri := "http://purl.org/dc/terms/requires",
    label := "Requires",
    definition := "A related resource that is required by the described resource to support its function, delivery, or coherence.",
    typeOfTerm := .property,
    comment := some "This property is intended to be used with non-literal values. This property is an inverse property of Is Required By.",
    subPropertyOf := [dc_relation, dcterms_relation] }

/-- Section 2 (Properties in the /terms/ namespace): `rights`, "Rights". -/
def t_rights : TermRecord :=
  { sec := 2, name := "rights",
    iri := dcterms_rights, uri := "http://purl.org/dc/terms/rights",
    label := "Rights",
    definition := "Information about rights held in and over the resource.",
    typeOfTerm := .property,
    comment := some "Typically, rights information includes a statement about various property rights associated with the resource, including intellectual property rights. Recommended practice is to refer to a rights statement with a URI. If this is not possible or feasible, a literal value (name, label, or short text) may be provided.",
    subPropertyOf := [dc_rights],
    rangeIncludes := [dcterms_RightsStatement] }

/-- Section 2 (Properties in the /terms/ namespace): `rightsHolder`, "Rights Holder". -/
def t_rightsHolder : TermRecord :=
  { sec := 2, name := "rightsHolder",
    iri := dcterms_rightsHolder, uri := "http://purl.org/dc/terms/rightsHolder",
    label := "Rights Holder",
    definition := "A person or organization owning or managing rights over the resource.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to refer to the rights holder with a URI. If this is not possible or feasible, a literal value that identifies the rights holder may be provided.",
    rangeIncludes := [dcterms_Agent] }

/-- Section 2 (Properties in the /terms/ namespace): `source`, "Source". -/
def t_source : TermRecord :=
  { sec := 2, name := "source",
    iri := dcterms_source, uri := "http://purl.org/dc/terms/source",
    label := "Source",
    definition := "A related resource from which the described resource is derived.",
    typeOfTerm := .property,
    comment := some "This property is intended to be used with non-literal values. The described resource may be derived from the related resource in whole or in part. Best practice is to identify the related resource by means of a URI or a string conforming to a formal identification system.",
    subPropertyOf := [dc_source, dcterms_relation] }

/-- Section 2 (Properties in the /terms/ namespace): `spatial`, "Spatial Coverage". -/
def t_spatial : TermRecord :=
  { sec := 2, name := "spatial",
    iri := dcterms_spatial, uri := "http://purl.org/dc/terms/spatial",
    label := "Spatial Coverage",
    definition := "Spatial characteristics of the resource.",
    typeOfTerm := .property,
    subPropertyOf := [dc_coverage, dcterms_coverage],
    rangeIncludes := [dcterms_Location] }

/-- Section 2 (Properties in the /terms/ namespace): `subject`, "Subject". -/
def t_subject : TermRecord :=
  { sec := 2, name := "subject",
    iri := dcterms_subject, uri := "http://purl.org/dc/terms/subject",
    label := "Subject",
    definition := "A topic of the resource.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to refer to the subject with a URI. If this is not possible or feasible, a literal value that identifies the subject may be provided. Both should preferably refer to a subject in a controlled vocabulary.",
    subPropertyOf := [dc_subject] }

/-- Section 2 (Properties in the /terms/ namespace): `tableOfContents`, "Table Of Contents". -/
def t_tableOfContents : TermRecord :=
  { sec := 2, name := "tableOfContents",
    iri := dcterms_tableOfContents, uri := "http://purl.org/dc/terms/tableOfContents",
    label := "Table Of Contents",
    definition := "A list of subunits of the resource.",
    typeOfTerm := .property,
    subPropertyOf := [dc_description, dcterms_description] }

/-- Section 2 (Properties in the /terms/ namespace): `temporal`, "Temporal Coverage". -/
def t_temporal : TermRecord :=
  { sec := 2, name := "temporal",
    iri := dcterms_temporal, uri := "http://purl.org/dc/terms/temporal",
    label := "Temporal Coverage",
    definition := "Temporal characteristics of the resource.",
    typeOfTerm := .property,
    subPropertyOf := [dc_coverage, dcterms_coverage],
    rangeIncludes := [dcterms_PeriodOfTime] }

/-- Section 2 (Properties in the /terms/ namespace): `title`, "Title". -/
def t_title : TermRecord :=
  { sec := 2, name := "title",
    iri := dcterms_title, uri := "http://purl.org/dc/terms/title",
    label := "Title",
    definition := "A name given to the resource.",
    typeOfTerm := .property,
    subPropertyOf := [dc_title],
    hasRange := [rdfs_Literal] }

/-- Section 2 (Properties in the /terms/ namespace): `type`, "Type". -/
def t_type : TermRecord :=
  { sec := 2, name := "type",
    iri := dcterms_type, uri := "http://purl.org/dc/terms/type",
    label := "Type",
    definition := "The nature or genre of the resource.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to use a controlled vocabulary such as the DCMI Type Vocabulary [DCMI-TYPE]. To describe the file format, physical medium, or dimensions of the resource, use the property Format.",
    subPropertyOf := [dc_type] }

/-- Section 2 (Properties in the /terms/ namespace): `valid`, "Date Valid". -/
def t_valid : TermRecord :=
  { sec := 2, name := "valid",
    iri := dcterms_valid, uri := "http://purl.org/dc/terms/valid",
    label := "Date Valid",
    definition := "Date (often a range) of validity of a resource.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to describe the date, date/time, or period of time as recommended for the property Date, of which this is a subproperty.",
    subPropertyOf := [dc_date, dcterms_date],
    hasRange := [rdfs_Literal] }

/-- All terms of Section 2, in document order. -/
def section2Terms : List TermRecord :=
  [t_abstract,
   t_accessRights,
   t_accrualMethod,
   t_accrualPeriodicity,
   t_accrualPolicy,
   t_alternative,
   t_audience,
   t_available,
   t_bibliographicCitation,
   t_conformsTo,
   t_contributor,
   t_coverage,
   t_created,
   t_creator,
   t_date,
   t_dateAccepted,
   t_dateCopyrighted,
   t_dateSubmitted,
   t_description,
   t_educationLevel,
   t_extent,
   t_format,
   t_hasFormat,
   t_hasPart,
   t_hasVersion,
   t_identifier,
   t_instructionalMethod,
   t_isFormatOf,
   t_isPartOf,
   t_isReferencedBy,
   t_isReplacedBy,
   t_isRequiredBy,
   t_issued,
   t_isVersionOf,
   t_language,
   t_license,
   t_mediator,
   t_medium,
   t_modified,
   t_provenance,
   t_publisher,
   t_references,
   t_relation,
   t_replaces,
   t_requires,
   t_rights,
   t_rightsHolder,
   t_source,
   t_spatial,
   t_subject,
   t_tableOfContents,
   t_temporal,
   t_title,
   t_type,
   t_valid]

/-! ## Section 3: Properties in the /elements/1.1/ namespace (15 terms) -/

/-- Section 3 (Properties in the /elements/1.1/ namespace): `contributor`, "Contributor". -/
def e_contributor : TermRecord :=
  { sec := 3, name := "contributor",
    iri := dc_contributor, uri := "http://purl.org/dc/elements/1.1/contributor",
    label := "Contributor",
    definition := "An entity responsible for making contributions to the resource.",
    typeOfTerm := .property,
    comment := some "The guidelines for using names of persons or organizations as creators also apply to contributors. Typically, the name of a Contributor should be used to indicate the entity.",
    note := some "A second property with the same name as this property has been declared in the dcterms: namespace. See the Introduction to the document DCMI Metadata Terms for an explanation." }

/-- Section 3 (Properties in the /elements/1.1/ namespace): `coverage`, "Coverage". -/
def e_coverage : TermRecord :=
  { sec := 3, name := "coverage",
    iri := dc_coverage, uri := "http://purl.org/dc/elements/1.1/coverage",
    label := "Coverage",
    definition := "The spatial or temporal topic of the resource, spatial applicability of the resource, or jurisdiction under which the resource is relevant.",
    typeOfTerm := .property,
    comment := some "Spatial topic and spatial applicability may be a named place or a location specified by its geographic coordinates. Temporal topic may be a named period, date, or date range. A jurisdiction may be a named administrative entity or a geographic place to which the resource applies. Recommended practice is to use a controlled vocabulary such as the Getty Thesaurus of Geographic Names [TGN]. Where appropriate, named places or time periods may be used in preference to numeric identifiers such as sets of coordinates or date ranges.",
    note := some "A second property with the same name as this property has been declared in the dcterms: namespace. See the Introduction to the document DCMI Metadata Terms for an explanation." }

/-- Section 3 (Properties in the /elements/1.1/ namespace): `creator`, "Creator". -/
def e_creator : TermRecord :=
  { sec := 3, name := "creator",
    iri := dc_creator, uri := "http://purl.org/dc/elements/1.1/creator",
    label := "Creator",
    definition := "An entity primarily responsible for making the resource.",
    typeOfTerm := .property,
    comment := some "Examples of a Creator include a person, an organization, or a service. Typically, the name of a Creator should be used to indicate the entity.",
    note := some "A second property with the same name as this property has been declared in the dcterms: namespace. See the Introduction to the document DCMI Metadata Terms for an explanation." }

/-- Section 3 (Properties in the /elements/1.1/ namespace): `date`, "Date". -/
def e_date : TermRecord :=
  { sec := 3, name := "date",
    iri := dc_date, uri := "http://purl.org/dc/elements/1.1/date",
    label := "Date",
    definition := "A point or period of time associated with an event in the lifecycle of the resource.",
    typeOfTerm := .property,
    comment := some "Date may be used to express temporal information at any level of granularity. Recommended practice is to express the date, date/time, or period of time according to ISO 8601-1 [ISO 8601-1] or a published profile of the ISO standard, such as the W3C Note on Date and Time Formats [W3CDTF] or the Extended Date/Time Format Specification [EDTF]. If the full date is unknown, month and year (YYYY-MM) or just year (YYYY) may be used. Date ranges may be specified using ISO 8601 period of time specification in which start and end dates are separated by a '/' (slash) character. Either the start or end date may be missing.",
    note := some "A second property with the same name as this property has been declared in the dcterms: namespace. See the Introduction to the document DCMI Metadata Terms for an explanation." }

/-- Section 3 (Properties in the /elements/1.1/ namespace): `description`, "Description". -/
def e_description : TermRecord :=
  { sec := 3, name := "description",
    iri := dc_description, uri := "http://purl.org/dc/elements/1.1/description",
    label := "Description",
    definition := "An account of the resource.",
    typeOfTerm := .property,
    comment := some "Description may include but is not limited to: an abstract, a table of contents, a graphical representation, or a free-text account of the resource.",
    note := some "A second property with the same name as this property has been declared in the dcterms: namespace. See the Introduction to the document DCMI Metadata Terms for an explanation." }

/-- Section 3 (Properties in the /elements/1.1/ namespace): `format`, "Format". -/
def e_format : TermRecord :=
  { sec := 3, name := "format",
    iri := dc_format, uri := "http://purl.org/dc/elements/1.1/format",
    label := "Format",
    definition := "The file format, physical medium, or dimensions of the resource.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to use a controlled vocabulary where available. For example, for file formats one could use the list of Internet Media Types [MIME].",
    note := some "A second property with the same name as this property has been declared in the dcterms: namespace. See the Introduction to the document DCMI Metadata Terms for an explanation." }

/-- Section 3 (Properties in the /elements/1.1/ namespace): `identifier`, "Identifier". -/
def e_identifier : TermRecord :=
  { sec := 3, name := "identifier",
    iri := dc_identifier, uri := "http://purl.org/dc/elements/1.1/identifier",
    label := "Identifier",
    definition := "An unambiguous reference to the resource within a given context.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to identify the resource by means of a string conforming to an identification system.",
    note := some "A second property with the same name as this property has been declared in the dcterms: namespace. See the Introduction to the document DCMI Metadata Terms for an explanation." }

/-- Section 3 (Properties in the /elements/1.1/ namespace): `language`, "Language". -/
def e_language : TermRecord :=
  { sec := 3, name := "language",
    iri := dc_language, uri := "http://purl.org/dc/elements/1.1/language",
    label := "Language",
    definition := "A language of the resource.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to use either a non-literal value representing a language from a controlled vocabulary such as ISO 639-2 or ISO 639-3, or a literal value consisting of an IETF Best Current Practice 47 [IETF-BCP47] language tag.",
    note := some "A second property with the same name as this property has been declared in the dcterms: namespace. See the Introduction to the document DCMI Metadata Terms for an explanation." }

/-- Section 3 (Properties in the /elements/1.1/ namespace): `publisher`, "Publisher". -/
def e_publisher : TermRecord :=
  { sec := 3, name := "publisher",
    iri := dc_publisher, uri := "http://purl.org/dc/elements/1.1/publisher",
    label := "Publisher",
    definition := "An entity responsible for making the resource available.",
    typeOfTerm := .property,
    comment := some "Examples of a Publisher include a person, an organization, or a service. Typically, the name of a Publisher should be used to indicate the entity.",
    note := some "A second property with the same name as this property has been declared in the dcterms: namespace. See the Introduction to the document DCMI Metadata Terms for an explanation." }

/-- Section 3 (Properties in the /elements/1.1/ namespace): `relation`, "Relation". -/
def e_relation : TermRecord :=
  { sec := 3, name := "relation",
    iri := dc_relation, uri := "http://purl.org/dc/elements/1.1/relation",
    label := "Relation",
    definition := "A related resource.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to identify the related resource by means of a URI. If this is not possible or feasible, a string conforming to a formal identification system may be provided.",
    note := some "A second property with the same name as this property has been declared in the dcterms: namespace. See the Introduction to the document DCMI Metadata Terms for an explanation." }

/-- Section 3 (Properties in the /elements/1.1/ namespace): `rights`, "Rights". -/
def e_rights : TermRecord :=
  { sec := 3, name := "rights",
    iri := dc_rights, uri := "http://purl.org/dc/elements/1.1/rights",
    label := "Rights",
    definition := "Information about rights held in and over the resource.",
    typeOfTerm := .property,
    comment := some "Typically, rights information includes a statement about various property rights associated with the resource, including intellectual property rights.",
    note := some "A second property with the same name as this property has been declared in the dcterms: namespace. See the Introduction to the document DCMI Metadata Terms for an explanation." }

/-- Section 3 (Properties in the /elements/1.1/ namespace): `source`, "Source". -/
def e_source : TermRecord :=
  { sec := 3, name := "source",
    iri := dc_source, uri := "http://purl.org/dc/elements/1.1/source",
    label := "Source",
    definition := "A related resource from which the described resource is derived.",
    typeOfTerm := .property,
    comment := some "The described resource may be derived from the related resource in whole or in part. Recommended best practice is to identify the related resource by means of a string conforming to a formal identification system.",
    note := some "A second property with the same name as this property has been declared in the dcterms: namespace. See the Introduction to the document DCMI Metadata Terms for an explanation." }

/-- Section 3 (Properties in the /elements/1.1/ namespace): `subject`, "Subject". -/
def e_subject : TermRecord :=
  { sec := 3, name := "subject",
    iri := dc_subject, uri := "http://purl.org/dc/elements/1.1/subject",
    label := "Subject",
    definition := "The topic of the resource.",
    typeOfTerm := .property,
    comment := some "Typically, the subject will be represented using keywords, key phrases, or classification codes. Recommended best practice is to use a controlled vocabulary.",
    note := some "A second property with the same name as this property has been declared in the dcterms: namespace. See the Introduction to the document DCMI Metadata Terms for an explanation." }

/-- Section 3 (Properties in the /elements/1.1/ namespace): `title`, "Title". -/
def e_title : TermRecord :=
  { sec := 3, name := "title",
    iri := dc_title, uri := "http://purl.org/dc/elements/1.1/title",
    label := "Title",
    definition := "A name given to the resource.",
    typeOfTerm := .property,
    note := some "A second property with the same name as this property has been declared in the dcterms: namespace. See the Introduction to the document DCMI Metadata Terms for an explanation." }

/-- Section 3 (Properties in the /elements/1.1/ namespace): `type`, "Type". -/
def e_type : TermRecord :=
  { sec := 3, name := "type",
    iri := dc_type, uri := "http://purl.org/dc/elements/1.1/type",
    label := "Type",
    definition := "The nature or genre of the resource.",
    typeOfTerm := .property,
    comment := some "Recommended practice is to use a controlled vocabulary such as the DCMI Type Vocabulary [DCMI-TYPE]. To describe the file format, physical medium, or dimensions of the resource, use the Format element.",
    note := some "A second property with the same name as this property has been declared in the dcterms: namespace. See the Introduction to the document DCMI Metadata Terms for an explanation." }

/-- All terms of Section 3, in document order. -/
def section3Terms : List TermRecord :=
  [e_contributor,
   e_coverage,
   e_creator,
   e_date,
   e_description,
   e_format,
   e_identifier,
   e_language,
   e_publisher,
   e_relation,
   e_rights,
   e_source,
   e_subject,
   e_title,
   e_type]

end Owl2Verify.SemWeb.Full.DcTerms
