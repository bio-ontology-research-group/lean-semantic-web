require 'rdf'; require 'rdf/nquads'; require 'rdf/normalize'
out = ARGV.shift
ARGV.each do |f|
  n = File.basename(f, '.nq')
  begin
    g = RDF::Repository.load(f, format: :nquads)
    r = g.dump(:normalize, algorithm: :rdfc10)
  rescue => e
    r = "ERR #{e.class} #{e.message[0,100]}\n"
  end
  File.write("#{out}/#{n}.rdf-normalize", r)
end
