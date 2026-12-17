# Run one case with the Ruby json-ld gem. Usage: ruby run_ruby.rb <case-dir>
require 'json'
require 'json/ld'
require 'rdf/nquads'

dir = ARGV[0]
c = JSON.parse(File.read(File.join(dir, 'case.json')))
docs = c['docs'] || {}
loader = lambda do |url, **_opts, &blk|
  f = docs[url.to_s]
  raise JSON::LD::JsonLdError::LoadingDocumentFailed, "no document for #{url}" unless f
  rd = JSON::LD::API::RemoteDocument.new(File.read(File.join(dir, f)), documentUrl: url.to_s, contentType: 'application/ld+json')
  blk ? blk.call(rd) : rd
end
opts = { documentLoader: loader }
opts[:base] = c['base'] if c['base']
(c['options'] || {}).each { |k, v| opts[k.to_sym] = v }
read = ->(f) { File.read(File.join(dir, f)) }
begin
  case c['op']
  when 'expand'
    puts JSON.pretty_generate(JSON::LD::API.expand(JSON.parse(read.(c['input'])), **opts))
  when 'compact'
    # JSON::LD::API.compact does not unwrap a map with an @context entry (API 9.1 compact() step 6),
    # so the runner unwraps it, as the gem's own test harness passes a context document.
    ctx = JSON.parse(read.(c['context']))
    ctx = ctx['@context'] if ctx.is_a?(Hash) && ctx.key?('@context') && ENV['RUBY_NO_UNWRAP'].nil?
    puts JSON.pretty_generate(JSON::LD::API.compact(JSON.parse(read.(c['input'])), ctx, **opts))
  when 'frame'
    puts JSON.pretty_generate(JSON::LD::API.frame(JSON.parse(read.(c['input'])), JSON.parse(read.(c['frame'])), **opts))
  when 'flatten'
    ctx = c['context'] ? JSON.parse(read.(c['context'])) : nil
    puts JSON.pretty_generate(JSON::LD::API.flatten(JSON.parse(read.(c['input'])), ctx, **opts))
  when 'toRdf'
    lines = []
    JSON::LD::API.toRdf(JSON.parse(read.(c['input'])), **opts) { |st| lines << RDF::NQuads::Writer.serialize(st).strip }
    puts lines.sort.join("\n")
  when 'fromRdf'
    repo = RDF::Repository.new
    RDF::NQuads::Reader.new(read.(c['input'])) { |r| r.each_statement { |s| repo << s } }
    puts JSON.pretty_generate(JSON::LD::API.fromRdf(repo, **opts))
  end
rescue JSON::LD::JsonLdError => e
  puts "ERROR: #{e.code rescue e.class} #{e.message.lines.first}"
rescue StandardError => e
  puts "ERROR: #{e.class} #{e.message.lines.first}"
end
