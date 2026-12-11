Audit "owl-syntax" (OWL 2 Manchester Syntax, OWL 2 XML Serialization, OWL 2 Conformance), Dec 2026.
Report: audit/semweb/newdefects/owl-syntax.md.   $DATA = the data root of the audit machine.

java/Load.java, java/run.sh, java/runm.sh
  Load a document with OWL API 3.5.7, 4.0.2, 4.5.29, 5.1.20, 5.5.1 (jars and dependencies from
  $DATA/semweb-audit-scratch/newdefects/owl-profiles/deps/<version>/lib) and print the axioms sorted.
  runm.sh forces the Manchester parser (FileDocumentSource with ManchesterSyntaxDocumentFormat in 4.x/5.x,
  org.coode.owlapi.manchesterowlsyntax.ManchesterOWLSyntaxOntologyParser called directly in 3.5.7),
  because automatic selection hands .omn files to the OBO parser, which accepts anything.
  OWL/XML:   INFMT=org.semanticweb.owlapi.formats.OWLXMLDocumentFormat INPARSER=org.coode.owlapi.owlxmlparser.OWLXMLParser run.sh f.owx
  Functional: INFMT=org.semanticweb.owlapi.formats.FunctionalSyntaxDocumentFormat INPARSER=org.coode.owlapi.functionalparser.OWLFunctionalSyntaxOWLParser run.sh f.ofn
  Writing: run.sh in.ofn <3.x format class> <4.x/5.x format class> <out prefix>
java/Validate.java   JDK 21 built-in XML Schema validator (com.sun.org.apache.xerces.internal), usage Validate schema.xsd docs
manchester/   *.omn inputs, *.out raw OWL API outputs (5 versions each); owlapy_*.py/.out (owlapy 1.7.0);
              robot/ (ROBOT 1.9.11 convert); render/ (OWL API Manchester writer, then re-parse);
              o19_ambiguity.py (exhaustive parse count of nested annotated lists) and its outputs
xml/          *.owx inputs; schema/ (local copies of the W3C schema file 2009/09/owl2-xml.xsd = owl2-xml-file.xsd,
              the schema printed in Section 3.4 = owl2-xml-printed.xsd, xml.xsd; only schemaLocation of xml.xsd made local);
              validate-jdk.out, validate-py.out (libxml2 via lxml, xmlschema 1.0 and 1.1); owlapi/ (OWL API outputs);
              horned.out, horned-x7.out (py-horned-owl 3.0.0); owlready.out (owlready2 0.51); write/ (OWL/XML written by
              OWL API and horned-owl, validated); real/ (validation of three published OWL/XML files, URLs inside)
conformance/  alt_semantics.py/.out (OWL 2 test export: approved tests with proposed partners); din-as-printed.ofn, din.out
sources/      text of the public-owl-comments messages cited (addresses removed)
