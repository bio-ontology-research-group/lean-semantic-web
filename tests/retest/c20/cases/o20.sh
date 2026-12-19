for n in 29 35; do f=cases/CID-example$n.json
 echo "--- Example $n"
 python3 -I -c "import json,sys; json.load(open('$f'))" 2>&1 | tail -1 | sed 's/^/python json: /'; 
 (cd node && node -e "try{JSON.parse(require('fs').readFileSync('../$f','utf8'));console.log('node JSON.parse: ok')}catch(e){console.log('node JSON.parse:',e.message)}")
 jq . $f 2>&1 >/dev/null | head -1 | sed 's/^/jq: /'
 ruby -rjson -e "begin; JSON.parse(File.read('$f')); puts 'ruby JSON.parse: ok'; rescue => e; puts 'ruby JSON.parse: '+e.message[0,100]; end"
done
