# Run the JSON-LD framing test suite with the Ruby json-ld gem. Usage: ruby suite_ruby.rb <tests-dir> <manifest> > results.json
require 'json'
require 'json/ld'
dir, man = ARGV
m = JSON.parse(File.read(man))
base = m['baseIri']
loader = lambda do |url, **_o, &blk|
  u = url.to_s
  raise JSON::LD::JsonLdError::LoadingDocumentFailed, "no document for #{u}" unless u.start_with?(base)
  rd = JSON::LD::API::RemoteDocument.new(File.read(File.join(dir, u[base.length..])), documentUrl: u, contentType: 'application/ld+json')
  blk ? blk.call(rd) : rd
end
res = {}
m['sequence'].each do |t|
  o = t['option'] || {}
  opts = { documentLoader: loader }
  opts[:base] = base + t['input'] unless o['noBase']
  %w[processingMode omitGraph ordered embed explicit requireAll omitDefault compactToRelative].each { |k| opts[k.to_sym] = o[k] if o.key?(k) }
  begin
    inp = o['byUrl'] ? base + t['input'] : JSON.parse(File.read(File.join(dir, t['input'])))
    fr = o['byUrl'] ? base + t['frame'] : JSON.parse(File.read(File.join(dir, t['frame'])))
    res[t['@id']] = { 'out' => JSON::LD::API.frame(inp, fr, **opts) }
  rescue JSON::LD::JsonLdError => e
    res[t['@id']] = { 'error' => (e.code rescue e.class.to_s), 'message' => e.message.lines.first.to_s }
  rescue StandardError => e
    res[t['@id']] = { 'error' => e.class.to_s, 'message' => e.message.lines.first.to_s }
  end
end
puts JSON.pretty_generate(res)
