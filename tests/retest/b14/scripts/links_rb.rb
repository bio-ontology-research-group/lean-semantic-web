require 'link_header'
File.readlines(ARGV[0]).each do |line|
  k, v = line.chomp.split("\t", 2); puts "CASE #{k} #{v}"
  begin
    l = LinkHeader.parse(v)
    puts "  link_header links: #{l.links.map { |x| [x.href, x.attr_pairs] }.inspect}"
    puts "  find_link(['rel','next']): #{l.find_link(['rel','next']).inspect}"
  rescue => e
    puts "  ERROR #{e.class} #{e.message}"
  end
end
