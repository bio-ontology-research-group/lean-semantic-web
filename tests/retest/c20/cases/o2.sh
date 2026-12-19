for n in 1 9 11 12 13; do f=cases/DIDCORE-example$n.json
 echo "--- DID Core Example $n"
 python3 -I -c "import json; json.load(open('$f'))" 2>&1 | tail -1 | sed 's/^/python json: /' | grep . || echo "python json: ok"
 (cd node && node -e "try{JSON.parse(require('fs').readFileSync('../$f','utf8'));console.log('node JSON.parse: ok')}catch(e){console.log('node JSON.parse:',e.message)}")
 jq . $f >/dev/null 2>$TMPDIR/jqerr && echo "jq: ok" || head -1 $TMPDIR/jqerr | sed 's/^/jq: /'
 ruby -rjson -e "begin; JSON.parse(File.read('$f')); puts 'ruby JSON.parse: ok'; rescue => e; puts 'ruby JSON.parse: '+e.message.lines.first.strip[0,90]; end"
done
