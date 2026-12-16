import Owl2Verify.SemWeb.Full.Rdf12Syntax.Base

/-!
# RDF 1.2 Schema: the vocabulary statements, compared with RDF 1.2 Semantics

RDF Schema describes its vocabulary in prose ("rdf:reifies is an instance of rdf:Property ...
The rdfs:domain of rdf:reifies is rdfs:Resource").  Each such sentence is one statement below,
written with prefixed names (`rdf:`, `rdfs:`); section numbers are kept.  The documents'
semantics (entailment, interpretations) belongs to RDF 1.2 Semantics and is not translated here;
the statements are compared with the axiomatic triples that document lists (RDF 1.2 Semantics
draft of 11 December 2026, saved for the RDF 1.2 audit), which are transcribed from its tables.
-/

namespace Owl2Verify.SemWeb.Full.Rdf12Syntax.Schema

open Owl2Verify.SemWeb.Full.Rdf12Syntax

/-- A statement about the vocabulary, with prefixed names. -/
structure Stmt where
  s : Text
  p : Text
  o : Text
  deriving DecidableEq, Repr

/-- A statement with the section that makes it. -/
structure SStmt where
  sec : Text
  st : Stmt
  deriving DecidableEq, Repr

/-- The statements of RDF 1.2 Schema sections 2-7, one per sentence of the form "X is an instance of
Y", "X is a subclass of Y", "The rdfs:domain of P is C", "The rdfs:range of P is C", "P is a
subproperty of Q" (section numbers kept; section 7 is non-normative). -/
def schemaStatements : List SStmt := [
  ⟨cps! "2.1.1", ⟨cps! "rdfs:Resource", cps! "rdf:type", cps! "rdfs:Class"⟩⟩,
  ⟨cps! "2.1.2", ⟨cps! "rdfs:Class", cps! "rdf:type", cps! "rdfs:Class"⟩⟩,
  ⟨cps! "2.1.3", ⟨cps! "rdfs:Literal", cps! "rdf:type", cps! "rdfs:Class"⟩⟩,
  ⟨cps! "2.1.3", ⟨cps! "rdfs:Literal", cps! "rdfs:subClassOf", cps! "rdfs:Resource"⟩⟩,
  ⟨cps! "2.1.4", ⟨cps! "rdfs:Datatype", cps! "rdf:type", cps! "rdfs:Class"⟩⟩,
  ⟨cps! "2.1.4", ⟨cps! "rdfs:Datatype", cps! "rdfs:subClassOf", cps! "rdfs:Class"⟩⟩,
  ⟨cps! "2.1.5", ⟨cps! "rdf:Property", cps! "rdf:type", cps! "rdfs:Class"⟩⟩,
  ⟨cps! "2.2.1", ⟨cps! "rdfs:range", cps! "rdf:type", cps! "rdf:Property"⟩⟩,
  ⟨cps! "2.2.1", ⟨cps! "rdfs:range", cps! "rdfs:range", cps! "rdfs:Class"⟩⟩,
  ⟨cps! "2.2.1", ⟨cps! "rdfs:range", cps! "rdfs:domain", cps! "rdf:Property"⟩⟩,
  ⟨cps! "2.2.2", ⟨cps! "rdfs:domain", cps! "rdf:type", cps! "rdf:Property"⟩⟩,
  ⟨cps! "2.2.2", ⟨cps! "rdfs:domain", cps! "rdfs:domain", cps! "rdf:Property"⟩⟩,
  ⟨cps! "2.2.2", ⟨cps! "rdfs:domain", cps! "rdfs:range", cps! "rdfs:Class"⟩⟩,
  ⟨cps! "2.2.3", ⟨cps! "rdf:type", cps! "rdf:type", cps! "rdf:Property"⟩⟩,
  ⟨cps! "2.2.3", ⟨cps! "rdf:type", cps! "rdfs:domain", cps! "rdfs:Resource"⟩⟩,
  ⟨cps! "2.2.3", ⟨cps! "rdf:type", cps! "rdfs:range", cps! "rdfs:Class"⟩⟩,
  ⟨cps! "2.2.4", ⟨cps! "rdfs:subClassOf", cps! "rdf:type", cps! "rdf:Property"⟩⟩,
  ⟨cps! "2.2.4", ⟨cps! "rdfs:subClassOf", cps! "rdfs:domain", cps! "rdfs:Class"⟩⟩,
  ⟨cps! "2.2.4", ⟨cps! "rdfs:subClassOf", cps! "rdfs:range", cps! "rdfs:Class"⟩⟩,
  ⟨cps! "2.2.5", ⟨cps! "rdfs:subPropertyOf", cps! "rdf:type", cps! "rdf:Property"⟩⟩,
  ⟨cps! "2.2.5", ⟨cps! "rdfs:subPropertyOf", cps! "rdfs:domain", cps! "rdf:Property"⟩⟩,
  ⟨cps! "2.2.5", ⟨cps! "rdfs:subPropertyOf", cps! "rdfs:range", cps! "rdf:Property"⟩⟩,
  ⟨cps! "2.3.1", ⟨cps! "rdfs:label", cps! "rdf:type", cps! "rdf:Property"⟩⟩,
  ⟨cps! "2.3.1", ⟨cps! "rdfs:label", cps! "rdfs:domain", cps! "rdfs:Resource"⟩⟩,
  ⟨cps! "2.3.1", ⟨cps! "rdfs:label", cps! "rdfs:range", cps! "rdfs:Literal"⟩⟩,
  ⟨cps! "2.3.2", ⟨cps! "rdfs:comment", cps! "rdf:type", cps! "rdf:Property"⟩⟩,
  ⟨cps! "2.3.2", ⟨cps! "rdfs:comment", cps! "rdfs:domain", cps! "rdfs:Resource"⟩⟩,
  ⟨cps! "2.3.2", ⟨cps! "rdfs:comment", cps! "rdfs:range", cps! "rdfs:Literal"⟩⟩,
  ⟨cps! "2.3.3", ⟨cps! "rdfs:seeAlso", cps! "rdf:type", cps! "rdf:Property"⟩⟩,
  ⟨cps! "2.3.3", ⟨cps! "rdfs:seeAlso", cps! "rdfs:domain", cps! "rdfs:Resource"⟩⟩,
  ⟨cps! "2.3.3", ⟨cps! "rdfs:seeAlso", cps! "rdfs:range", cps! "rdfs:Resource"⟩⟩,
  ⟨cps! "2.3.4", ⟨cps! "rdfs:isDefinedBy", cps! "rdf:type", cps! "rdf:Property"⟩⟩,
  ⟨cps! "2.3.4", ⟨cps! "rdfs:isDefinedBy", cps! "rdfs:subPropertyOf", cps! "rdfs:seeAlso"⟩⟩,
  ⟨cps! "2.3.4", ⟨cps! "rdfs:isDefinedBy", cps! "rdfs:domain", cps! "rdfs:Resource"⟩⟩,
  ⟨cps! "2.3.4", ⟨cps! "rdfs:isDefinedBy", cps! "rdfs:range", cps! "rdfs:Resource"⟩⟩,
  ⟨cps! "3.1", ⟨cps! "rdf:langString", cps! "rdf:type", cps! "rdfs:Datatype"⟩⟩,
  ⟨cps! "3.1", ⟨cps! "rdf:langString", cps! "rdfs:subClassOf", cps! "rdfs:Literal"⟩⟩,
  ⟨cps! "3.2", ⟨cps! "rdf:dirLangString", cps! "rdf:type", cps! "rdfs:Datatype"⟩⟩,
  ⟨cps! "3.2", ⟨cps! "rdf:dirLangString", cps! "rdfs:subClassOf", cps! "rdfs:Literal"⟩⟩,
  ⟨cps! "3.3", ⟨cps! "rdf:HTML", cps! "rdf:type", cps! "rdfs:Datatype"⟩⟩,
  ⟨cps! "3.3", ⟨cps! "rdf:HTML", cps! "rdfs:subClassOf", cps! "rdfs:Literal"⟩⟩,
  ⟨cps! "3.4", ⟨cps! "rdf:XMLLiteral", cps! "rdf:type", cps! "rdfs:Datatype"⟩⟩,
  ⟨cps! "3.4", ⟨cps! "rdf:XMLLiteral", cps! "rdfs:subClassOf", cps! "rdfs:Literal"⟩⟩,
  ⟨cps! "3.5", ⟨cps! "rdf:JSON", cps! "rdf:type", cps! "rdfs:Datatype"⟩⟩,
  ⟨cps! "3.5", ⟨cps! "rdf:JSON", cps! "rdfs:subClassOf", cps! "rdfs:Literal"⟩⟩,
  ⟨cps! "4.1", ⟨cps! "rdf:List", cps! "rdf:type", cps! "rdfs:Class"⟩⟩,
  ⟨cps! "4.2", ⟨cps! "rdf:first", cps! "rdf:type", cps! "rdf:Property"⟩⟩,
  ⟨cps! "4.2", ⟨cps! "rdf:first", cps! "rdfs:domain", cps! "rdf:List"⟩⟩,
  ⟨cps! "4.2", ⟨cps! "rdf:first", cps! "rdfs:range", cps! "rdfs:Resource"⟩⟩,
  ⟨cps! "4.3", ⟨cps! "rdf:rest", cps! "rdf:type", cps! "rdf:Property"⟩⟩,
  ⟨cps! "4.3", ⟨cps! "rdf:rest", cps! "rdfs:domain", cps! "rdf:List"⟩⟩,
  ⟨cps! "4.3", ⟨cps! "rdf:rest", cps! "rdfs:range", cps! "rdf:List"⟩⟩,
  ⟨cps! "4.4", ⟨cps! "rdf:nil", cps! "rdf:type", cps! "rdf:List"⟩⟩,
  ⟨cps! "5.1", ⟨cps! "rdfs:Proposition", cps! "rdf:type", cps! "rdfs:Class"⟩⟩,
  ⟨cps! "5.1", ⟨cps! "rdfs:Proposition", cps! "rdfs:subClassOf", cps! "rdfs:Resource"⟩⟩,
  ⟨cps! "5.2", ⟨cps! "rdf:reifies", cps! "rdf:type", cps! "rdf:Property"⟩⟩,
  ⟨cps! "5.2", ⟨cps! "rdf:reifies", cps! "rdfs:domain", cps! "rdfs:Resource"⟩⟩,
  ⟨cps! "5.2", ⟨cps! "rdf:reifies", cps! "rdfs:range", cps! "rdfs:Proposition"⟩⟩,
  ⟨cps! "6.1", ⟨cps! "rdf:value", cps! "rdf:type", cps! "rdf:Property"⟩⟩,
  ⟨cps! "6.1", ⟨cps! "rdf:value", cps! "rdfs:domain", cps! "rdfs:Resource"⟩⟩,
  ⟨cps! "6.1", ⟨cps! "rdf:value", cps! "rdfs:range", cps! "rdfs:Resource"⟩⟩,
  ⟨cps! "7.1.2", ⟨cps! "rdf:Bag", cps! "rdfs:subClassOf", cps! "rdfs:Container"⟩⟩,
  ⟨cps! "7.1.3", ⟨cps! "rdf:Seq", cps! "rdfs:subClassOf", cps! "rdfs:Container"⟩⟩,
  ⟨cps! "7.1.4", ⟨cps! "rdf:Alt", cps! "rdfs:subClassOf", cps! "rdfs:Container"⟩⟩,
  ⟨cps! "7.1.5", ⟨cps! "rdfs:ContainerMembershipProperty", cps! "rdfs:subClassOf", cps! "rdf:Property"⟩⟩,
  ⟨cps! "7.1.6", ⟨cps! "rdfs:member", cps! "rdf:type", cps! "rdf:Property"⟩⟩,
  ⟨cps! "7.1.6", ⟨cps! "rdfs:member", cps! "rdfs:domain", cps! "rdfs:Resource"⟩⟩,
  ⟨cps! "7.1.6", ⟨cps! "rdfs:member", cps! "rdfs:range", cps! "rdfs:Resource"⟩⟩,
  ⟨cps! "7.2.1", ⟨cps! "rdf:Statement", cps! "rdf:type", cps! "rdfs:Class"⟩⟩,
  ⟨cps! "7.2.2", ⟨cps! "rdf:subject", cps! "rdf:type", cps! "rdf:Property"⟩⟩,
  ⟨cps! "7.2.2", ⟨cps! "rdf:subject", cps! "rdfs:domain", cps! "rdf:Statement"⟩⟩,
  ⟨cps! "7.2.2", ⟨cps! "rdf:subject", cps! "rdfs:range", cps! "rdfs:Resource"⟩⟩,
  ⟨cps! "7.2.3", ⟨cps! "rdf:predicate", cps! "rdf:type", cps! "rdf:Property"⟩⟩,
  ⟨cps! "7.2.3", ⟨cps! "rdf:predicate", cps! "rdfs:domain", cps! "rdf:Statement"⟩⟩,
  ⟨cps! "7.2.3", ⟨cps! "rdf:predicate", cps! "rdfs:range", cps! "rdfs:Resource"⟩⟩,
  ⟨cps! "7.2.4", ⟨cps! "rdf:object", cps! "rdf:type", cps! "rdf:Property"⟩⟩,
  ⟨cps! "7.2.4", ⟨cps! "rdf:object", cps! "rdfs:domain", cps! "rdf:Statement"⟩⟩,
  ⟨cps! "7.2.4", ⟨cps! "rdf:object", cps! "rdfs:range", cps! "rdfs:Resource"⟩⟩]

/-- 8.2 table: property, domain, range. -/
def table82 : List (Text × Text × Text) := [
  (cps! "rdf:type", cps! "rdfs:Resource", cps! "rdfs:Class"),
  (cps! "rdf:reifies", cps! "rdfs:Resource", cps! "rdfs:Proposition"),
  (cps! "rdfs:subClassOf", cps! "rdfs:Class", cps! "rdfs:Class"),
  (cps! "rdfs:subPropertyOf", cps! "rdf:Property", cps! "rdf:Property"),
  (cps! "rdfs:domain", cps! "rdf:Property", cps! "rdfs:Class"),
  (cps! "rdfs:range", cps! "rdf:Property", cps! "rdfs:Class"),
  (cps! "rdfs:label", cps! "rdfs:Resource", cps! "rdfs:Literal"),
  (cps! "rdfs:comment", cps! "rdfs:Resource", cps! "rdfs:Literal"),
  (cps! "rdfs:member", cps! "rdfs:Resource", cps! "rdfs:Resource"),
  (cps! "rdf:first", cps! "rdf:List", cps! "rdfs:Resource"),
  (cps! "rdf:rest", cps! "rdf:List", cps! "rdf:List"),
  (cps! "rdfs:seeAlso", cps! "rdfs:Resource", cps! "rdfs:Resource"),
  (cps! "rdfs:isDefinedBy", cps! "rdfs:Resource", cps! "rdfs:Resource"),
  (cps! "rdf:value", cps! "rdfs:Resource", cps! "rdfs:Resource"),
  (cps! "rdf:subject", cps! "rdf:Statement", cps! "rdfs:Resource"),
  (cps! "rdf:predicate", cps! "rdf:Statement", cps! "rdfs:Resource"),
  (cps! "rdf:object", cps! "rdf:Statement", cps! "rdfs:Resource")]

/-- RDF 1.2 Semantics, "RDF axioms" (without the rdf:_n family). -/
def rdfAxioms : List Stmt := [
  ⟨cps! "rdf:type", cps! "rdf:type", cps! "rdf:Property"⟩,
  ⟨cps! "rdf:subject", cps! "rdf:type", cps! "rdf:Property"⟩,
  ⟨cps! "rdf:predicate", cps! "rdf:type", cps! "rdf:Property"⟩,
  ⟨cps! "rdf:object", cps! "rdf:type", cps! "rdf:Property"⟩,
  ⟨cps! "rdf:reifies", cps! "rdf:type", cps! "rdf:Property"⟩,
  ⟨cps! "rdf:first", cps! "rdf:type", cps! "rdf:Property"⟩,
  ⟨cps! "rdf:rest", cps! "rdf:type", cps! "rdf:Property"⟩,
  ⟨cps! "rdf:value", cps! "rdf:type", cps! "rdf:Property"⟩,
  ⟨cps! "rdf:nil", cps! "rdf:type", cps! "rdf:List"⟩]

/-- RDF 1.2 Semantics, "RDFS axiomatic triples" (without the rdf:_n family). -/
def rdfsAxioms : List Stmt := [
  ⟨cps! "rdf:type", cps! "rdfs:domain", cps! "rdfs:Resource"⟩,
  ⟨cps! "rdf:reifies", cps! "rdfs:domain", cps! "rdfs:Resource"⟩,
  ⟨cps! "rdfs:domain", cps! "rdfs:domain", cps! "rdf:Property"⟩,
  ⟨cps! "rdfs:range", cps! "rdfs:domain", cps! "rdf:Property"⟩,
  ⟨cps! "rdfs:subPropertyOf", cps! "rdfs:domain", cps! "rdf:Property"⟩,
  ⟨cps! "rdfs:subClassOf", cps! "rdfs:domain", cps! "rdfs:Class"⟩,
  ⟨cps! "rdf:subject", cps! "rdfs:domain", cps! "rdf:Statement"⟩,
  ⟨cps! "rdf:predicate", cps! "rdfs:domain", cps! "rdf:Statement"⟩,
  ⟨cps! "rdf:object", cps! "rdfs:domain", cps! "rdf:Statement"⟩,
  ⟨cps! "rdfs:member", cps! "rdfs:domain", cps! "rdfs:Resource"⟩,
  ⟨cps! "rdf:first", cps! "rdfs:domain", cps! "rdf:List"⟩,
  ⟨cps! "rdf:rest", cps! "rdfs:domain", cps! "rdf:List"⟩,
  ⟨cps! "rdfs:seeAlso", cps! "rdfs:domain", cps! "rdfs:Resource"⟩,
  ⟨cps! "rdfs:isDefinedBy", cps! "rdfs:domain", cps! "rdfs:Resource"⟩,
  ⟨cps! "rdfs:comment", cps! "rdfs:domain", cps! "rdfs:Resource"⟩,
  ⟨cps! "rdfs:label", cps! "rdfs:domain", cps! "rdfs:Resource"⟩,
  ⟨cps! "rdf:value", cps! "rdfs:domain", cps! "rdfs:Resource"⟩,
  ⟨cps! "rdf:type", cps! "rdfs:range", cps! "rdfs:Class"⟩,
  ⟨cps! "rdf:reifies", cps! "rdfs:range", cps! "rdfs:Proposition"⟩,
  ⟨cps! "rdfs:domain", cps! "rdfs:range", cps! "rdfs:Class"⟩,
  ⟨cps! "rdfs:range", cps! "rdfs:range", cps! "rdfs:Class"⟩,
  ⟨cps! "rdfs:subPropertyOf", cps! "rdfs:range", cps! "rdf:Property"⟩,
  ⟨cps! "rdfs:subClassOf", cps! "rdfs:range", cps! "rdfs:Class"⟩,
  ⟨cps! "rdf:subject", cps! "rdfs:range", cps! "rdfs:Resource"⟩,
  ⟨cps! "rdf:predicate", cps! "rdfs:range", cps! "rdfs:Resource"⟩,
  ⟨cps! "rdf:object", cps! "rdfs:range", cps! "rdfs:Resource"⟩,
  ⟨cps! "rdfs:member", cps! "rdfs:range", cps! "rdfs:Resource"⟩,
  ⟨cps! "rdf:first", cps! "rdfs:range", cps! "rdfs:Resource"⟩,
  ⟨cps! "rdf:rest", cps! "rdfs:range", cps! "rdf:List"⟩,
  ⟨cps! "rdfs:seeAlso", cps! "rdfs:range", cps! "rdfs:Resource"⟩,
  ⟨cps! "rdfs:isDefinedBy", cps! "rdfs:range", cps! "rdfs:Resource"⟩,
  ⟨cps! "rdfs:comment", cps! "rdfs:range", cps! "rdfs:Literal"⟩,
  ⟨cps! "rdfs:label", cps! "rdfs:range", cps! "rdfs:Literal"⟩,
  ⟨cps! "rdf:value", cps! "rdfs:range", cps! "rdfs:Resource"⟩,
  ⟨cps! "rdf:Alt", cps! "rdfs:subClassOf", cps! "rdfs:Container"⟩,
  ⟨cps! "rdf:Bag", cps! "rdfs:subClassOf", cps! "rdfs:Container"⟩,
  ⟨cps! "rdf:Seq", cps! "rdfs:subClassOf", cps! "rdfs:Container"⟩,
  ⟨cps! "rdfs:ContainerMembershipProperty", cps! "rdfs:subClassOf", cps! "rdf:Property"⟩,
  ⟨cps! "rdfs:Proposition", cps! "rdfs:subClassOf", cps! "rdfs:Resource"⟩,
  ⟨cps! "rdfs:isDefinedBy", cps! "rdfs:subPropertyOf", cps! "rdfs:seeAlso"⟩,
  ⟨cps! "rdfs:Datatype", cps! "rdfs:subClassOf", cps! "rdfs:Class"⟩]

/-- RDF 1.2 Semantics, "Some rdfs-valid triples". -/
def rdfsValid : List Stmt := [
  ⟨cps! "rdfs:Resource", cps! "rdf:type", cps! "rdfs:Class"⟩,
  ⟨cps! "rdfs:Class", cps! "rdf:type", cps! "rdfs:Class"⟩,
  ⟨cps! "rdfs:Literal", cps! "rdf:type", cps! "rdfs:Class"⟩,
  ⟨cps! "rdf:XMLLiteral", cps! "rdf:type", cps! "rdfs:Class"⟩,
  ⟨cps! "rdf:HTML", cps! "rdf:type", cps! "rdfs:Class"⟩,
  ⟨cps! "rdfs:Datatype", cps! "rdf:type", cps! "rdfs:Class"⟩,
  ⟨cps! "rdf:Seq", cps! "rdf:type", cps! "rdfs:Class"⟩,
  ⟨cps! "rdf:Bag", cps! "rdf:type", cps! "rdfs:Class"⟩,
  ⟨cps! "rdf:Alt", cps! "rdf:type", cps! "rdfs:Class"⟩,
  ⟨cps! "rdfs:Container", cps! "rdf:type", cps! "rdfs:Class"⟩,
  ⟨cps! "rdf:List", cps! "rdf:type", cps! "rdfs:Class"⟩,
  ⟨cps! "rdfs:ContainerMembershipProperty", cps! "rdf:type", cps! "rdfs:Class"⟩,
  ⟨cps! "rdf:Property", cps! "rdf:type", cps! "rdfs:Class"⟩,
  ⟨cps! "rdf:Statement", cps! "rdf:type", cps! "rdfs:Class"⟩,
  ⟨cps! "rdfs:Proposition", cps! "rdf:type", cps! "rdfs:Class"⟩,
  ⟨cps! "rdfs:domain", cps! "rdf:type", cps! "rdf:Property"⟩,
  ⟨cps! "rdfs:range", cps! "rdf:type", cps! "rdf:Property"⟩,
  ⟨cps! "rdfs:subPropertyOf", cps! "rdf:type", cps! "rdf:Property"⟩,
  ⟨cps! "rdfs:subClassOf", cps! "rdf:type", cps! "rdf:Property"⟩,
  ⟨cps! "rdfs:member", cps! "rdf:type", cps! "rdf:Property"⟩,
  ⟨cps! "rdfs:seeAlso", cps! "rdf:type", cps! "rdf:Property"⟩,
  ⟨cps! "rdfs:isDefinedBy", cps! "rdf:type", cps! "rdf:Property"⟩,
  ⟨cps! "rdfs:comment", cps! "rdf:type", cps! "rdf:Property"⟩,
  ⟨cps! "rdfs:label", cps! "rdf:type", cps! "rdf:Property"⟩]

def schemaSet : List Stmt := schemaStatements.map SStmt.st

/-- The statements RDF 1.2 adds (Appendix G: "Added the datatype rdf:dirLangString", "Added the
datatype rdf:JSON", "Added the class rdfs:Proposition and the property rdf:reifies"). -/
def newIn12 : List Stmt :=
  [⟨cps! "rdf:dirLangString", cps! "rdf:type", cps! "rdfs:Datatype"⟩,
   ⟨cps! "rdf:dirLangString", cps! "rdfs:subClassOf", cps! "rdfs:Literal"⟩,
   ⟨cps! "rdf:JSON", cps! "rdf:type", cps! "rdfs:Datatype"⟩,
   ⟨cps! "rdf:JSON", cps! "rdfs:subClassOf", cps! "rdfs:Literal"⟩,
   ⟨cps! "rdfs:Proposition", cps! "rdf:type", cps! "rdfs:Class"⟩,
   ⟨cps! "rdfs:Proposition", cps! "rdfs:subClassOf", cps! "rdfs:Resource"⟩,
   ⟨cps! "rdf:reifies", cps! "rdf:type", cps! "rdf:Property"⟩,
   ⟨cps! "rdf:reifies", cps! "rdfs:domain", cps! "rdfs:Resource"⟩,
   ⟨cps! "rdf:reifies", cps! "rdfs:range", cps! "rdfs:Proposition"⟩]

theorem new_statements_present : newIn12.all schemaSet.contains = true := by decide +kernel

/-- Every RDF axiom and every RDFS axiomatic triple of RDF 1.2 Semantics (apart from the `rdf:_n`
family) is a statement of RDF Schema; in particular `rdf:reifies rdf:type rdf:Property`,
`rdf:reifies rdfs:domain rdfs:Resource`, `rdf:reifies rdfs:range rdfs:Proposition`,
`rdfs:Proposition rdfs:subClassOf rdfs:Resource`. -/
theorem semantics_axioms_in_schema :
    rdfAxioms.length = 9 ∧ rdfsAxioms.length = 41 ∧
    rdfAxioms.all schemaSet.contains = true ∧ rdfsAxioms.all schemaSet.contains = true := by
  decide +kernel

/-- The Schema statements that are neither axioms nor among the listed rdfs-valid triples of
the Semantics: `rdfs:Literal rdfs:subClassOf rdfs:Resource` and the ten statements of section 3
about the five RDF datatypes.  In the Semantics these hold only for recognised datatypes
("If x is in ICEXT(I(rdfs:Datatype)) then ..."), and `rdf:JSON` is not in its RDF vocabulary
(Observation 13). -/
theorem schema_beyond_semantics :
    (schemaStatements.filter fun x =>
        !(rdfAxioms.contains x.st || rdfsAxioms.contains x.st || rdfsValid.contains x.st)).map SStmt.sec =
      [cps! "2.1.3", cps! "3.1", cps! "3.1", cps! "3.2", cps! "3.2", cps! "3.3", cps! "3.3",
       cps! "3.4", cps! "3.4", cps! "3.5", cps! "3.5"] := by
  decide +kernel

/-- The non-normative table 8.2 agrees with the domain and range sentences of the prose. -/
theorem table_matches_prose :
    table82.length = 17 ∧
    table82.all (fun (p, d, r) =>
      schemaSet.contains ⟨p, cps! "rdfs:domain", d⟩ && schemaSet.contains ⟨p, cps! "rdfs:range", r⟩) = true := by
  decide +kernel

/-- Appendix B.1, "The following registry table lists all the IRIs defined in the rdf:
namespace". -/
def registry : List Text :=
  [cps! "Alt", cps! "Bag", cps! "Seq", cps! "HTML", cps! "JSON", cps! "XMLLiteral", cps! "List",
   cps! "Property", cps! "Statement", cps! "nil", cps! "rest", cps! "dirLangString", cps! "first",
   cps! "langString", cps! "object", cps! "predicate", cps! "subject", cps! "reifies", cps! "type",
   cps! "value", cps! "CompoundLiteral", cps! "direction", cps! "language", cps! "PlainLiteral",
   cps! "langRange", cps! "PropositionForm", cps! "propositionFormSubject",
   cps! "propositionFormPredicate", cps! "propositionFormObject"]

/-- RDF/XML 1.2 4.1: "The RDF Vocabulary ... consists of the following names only" (without
`_n`). -/
def xmlVocabulary : List Text :=
  [cps! "RDF", cps! "Description", cps! "ID", cps! "about", cps! "annotation", cps! "annotationNodeID",
   cps! "datatype", cps! "li", cps! "nodeID", cps! "parseType", cps! "resource", cps! "version",
   cps! "Seq", cps! "Bag", cps! "Alt", cps! "Statement", cps! "Property", cps! "XMLLiteral", cps! "List",
   cps! "subject", cps! "predicate", cps! "object", cps! "type", cps! "value", cps! "first", cps! "rest",
   cps! "nil"]

/-- The two lists disagree (Observation 12): RDF/XML's "names only" list lacks `reifies`,
`langString`, `dirLangString`, `HTML`, `JSON` (and the registry's JSON-LD and OWL entries); the
registry lacks the twelve syntax names of RDF/XML and the `_n` properties. -/
theorem registry_vs_xml_vocabulary :
    (registry.filter fun n => !xmlVocabulary.contains n).length = 14 ∧
    [cps! "reifies", cps! "langString", cps! "dirLangString", cps! "HTML", cps! "JSON"].all
      (fun n => registry.contains n && !xmlVocabulary.contains n) = true ∧
    (xmlVocabulary.filter fun n => !registry.contains n) =
      [cps! "RDF", cps! "Description", cps! "ID", cps! "about", cps! "annotation", cps! "annotationNodeID",
       cps! "datatype", cps! "li", cps! "nodeID", cps! "parseType", cps! "resource", cps! "version"] := by
  decide +kernel

/-- Schema 3.6: the local names (in `http://www.w3.org/2001/XMLSchema#`) of the RDF-compatible
XSD datatypes, in the order of the list (core types, IEEE floating point, time and date,
recurring and partial dates, duration, limited-range integers, binary data, miscellaneous). -/
def rdfCompatibleXsd : List Text :=
  [cps! "string", cps! "boolean", cps! "decimal", cps! "integer",
   cps! "double", cps! "float", cps! "date", cps! "time",
   cps! "dateTime", cps! "dateTimeStamp", cps! "gYear", cps! "gMonth",
   cps! "gDay", cps! "gYearMonth", cps! "gMonthDay", cps! "duration",
   cps! "yearMonthDuration", cps! "dayTimeDuration", cps! "byte", cps! "short",
   cps! "int", cps! "long", cps! "unsignedByte", cps! "unsignedShort",
   cps! "unsignedInt", cps! "unsignedLong", cps! "positiveInteger", cps! "nonNegativeInteger",
   cps! "negativeInteger", cps! "nonPositiveInteger", cps! "hexBinary", cps! "base64Binary",
   cps! "anyURI", cps! "language", cps! "normalizedString", cps! "token",
   cps! "NMTOKEN", cps! "Name", cps! "NCName"]

theorem rdfCompatibleXsd_count : rdfCompatibleXsd.length = 39 ∧ rdfCompatibleXsd.Nodup := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Rdf12Syntax.Schema
