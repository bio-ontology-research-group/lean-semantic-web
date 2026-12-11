#!/bin/bash
# Manchester syntax: force the Manchester parser in every OWL API version
export INFMT=org.semanticweb.owlapi.formats.ManchesterSyntaxDocumentFormat
export INPARSER=org.coode.owlapi.manchesterowlsyntax.ManchesterOWLSyntaxOntologyParser
exec "$(dirname "$0")/run.sh" "$@"
