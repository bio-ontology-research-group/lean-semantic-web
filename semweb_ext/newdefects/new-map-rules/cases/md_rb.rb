require "rdf/microdata"; require "rdf/ntriples"
begin
  g = RDF::Graph.new
  RDF::Microdata::Reader.open(ARGV[0], base_uri: "http://example.org/base") {|r| r.each_statement {|s| puts "#{s.subject} #{s.predicate} #{s.object}" } }
  puts "END"
rescue SystemStackError => e
  puts "ERROR SystemStackError: stack level too deep"
rescue => e
  puts "ERROR #{e.class}: #{e.message[0,100]}"
end
