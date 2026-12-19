require 'json'
puts "ruby #{RUBY_VERSION} json #{JSON::VERSION}"
ARGV.each{|f| begin; JSON.parse(File.read(f)); puts "#{f} parsed"; rescue => e; puts "#{f} #{e.class}: #{e.message[0,100]}"; end}
