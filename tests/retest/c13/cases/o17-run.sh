cd .
for f in as-printed trailing-commas-removed missing-comma-added; do
 echo "## $f"
 python3 -c "import json,sys;json.load(open('cases/o17/$f.json'));print('python json: ok')" 2>&1 | tail -1
 tools/venv/bin/python -c "import json5;json5.load(open('cases/o17/$f.json'));print('json5 (python): ok')" 2>&1 | tail -1
 node -e "JSON.parse(require('fs').readFileSync('cases/o17/$f.json','utf8'));console.log('node JSON.parse: ok')" 2>&1 | grep -E "ok|SyntaxError" | head -1
 jq . cases/o17/$f.json >/dev/null 2>/dev/null && echo "jq: ok" || echo "jq: parse error"
done
