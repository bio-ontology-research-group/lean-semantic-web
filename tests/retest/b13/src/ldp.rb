require 'rdf'; require 'rdf/turtle'; require 'ld/patch'
data = ARGV[0]
ARGV[1..-1].each do |pf|
  g = RDF::Graph.load(data)
  print "#{File.basename(pf)} on #{File.basename(data)}: "
  begin
    patch = LD::Patch.parse(File.read(pf))
    print "parse OK; "
    patch.execute(g)
    puts "execute OK; list now: " + g.query([RDF::URI('http://example.org/s'), RDF::URI('http://example.org/list'), nil]).map { |s| RDF::List.new(subject: s.object, graph: g).to_a.map(&:to_s).inspect }.join
  rescue Exception => e
    puts "#{e.class}: #{e.message.lines.first.to_s.strip[0,160]}"
  end
end
