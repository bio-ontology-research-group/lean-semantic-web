require 'rdf/rdfa'; require 'rdf/turtle'
g = RDF::Graph.load(ARGV[0])
g.subjects.each do |s|
  c = RDF::RDFa::Context.new(s)
  c.parse(g.query([s, nil, nil]))
  puts "#{s} => default vocabulary = #{c.vocabulary.inspect}"
end
