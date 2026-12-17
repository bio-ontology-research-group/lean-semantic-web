require 'rdf'; require 'rdf/nquads'; require 'rdf/normalize'; require 'digest'
puts "rdf-normalize #{RDF::Normalize::VERSION::STRING rescue Gem.loaded_specs['rdf-normalize'].version}"
%w[issue233 champin hafeok_iri control].each do |n|
  c=Hash.new(0); err=0
  Dir["data/#{n}/*.nq"].sort.each do |f|
    begin
      g=RDF::Repository.load(f, format: :nquads)
      out=g.dump(:normalize, algorithm: ARGV[0].to_sym)
    rescue => e
      err+=1; out="ERR #{e.class}"
    end
    c[Digest::SHA256.hexdigest(out)[0,12]]+=1
  end
  puts "rdf-normalize #{ARGV[0]} #{n} errors=#{err} #{c.size} distinct #{c}"
end
