require 'addressable/template'
t = Addressable::Template.new("/csvm?file={url}")
puts "addressable #{Addressable::VERSION::STRING} : " + t.expand({"url" => "http://example.org/south-west/devon.csv"}).to_s
