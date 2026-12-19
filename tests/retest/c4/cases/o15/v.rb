require 'jwt'; require 'json'
tok=File.read('cases/o15/token.jwt'); jwk=JWT::JWK.new(JSON.parse(File.read('cases/o15/pub.jwk')))
begin
  p,h=JWT.decode(tok,jwk.verify_key,true,{algorithms:['ES256'],verify_expiration:false,verify_iat:false,verify_aud:false})
  puts "ruby-jwt #{JWT::VERSION::STRING}: VERIFIED header #{h.to_json}"
rescue => e
  puts "ruby-jwt: FAILED #{e.class} #{e.message}"
end
