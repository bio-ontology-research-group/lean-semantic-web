require 'rdf'; require 'rdf/nquads'; require 'rdf/normalize'
puts "rdf-normalize #{RDF::Normalize::VERSION}"
g = RDF::Repository.load(ARGV[0], format: :nquads)
[:urgna2012, :rdfc10].each do |a|
  puts "## #{a}"; puts g.dump(:normalize, algorithm: a)
end
