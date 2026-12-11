require 'rdf/rdfa'; require 'rdf/ntriples'
f, fmt = ARGV
g = RDF::Graph.new
RDF::RDFa::Reader.open(f, base_uri: 'http://example.org/base', format: :rdfa, **(fmt ? {host_language: fmt.to_sym} : {})) {|r| g << r}
puts g.dump(:ntriples)
