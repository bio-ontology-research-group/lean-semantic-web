require 'uri'
u=URI.parse("https://controller.example/123#key-456"); doc="https://controller.example/123"
puts "ruby URI#fragment: #{u.fragment.inspect} -> doc id + fragment = #{doc+u.fragment}"
