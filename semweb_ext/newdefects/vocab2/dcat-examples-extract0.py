# Step 0: extract all <pre> blocks of the saved DCAT 3 REC (https://www.w3.org/TR/vocab-dcat-3/) into dcat3_examples.json
# usage: python -I dcat-examples-extract0.py dcat3.html dcat3_examples.json ; then dcat-examples-extract.py (adds a prefix header, keeps the 46 blocks that parse as Turtle)
import re,html,json,sys
t=open(sys.argv[1],encoding='utf8').read()
blocks=[html.unescape(re.sub(r'<[^>]+>','',m.group(1))).replace('\xa0',' ') for m in re.finditer(r'<pre[^>]*>(.*?)</pre>',t,re.S)]
json.dump(blocks,open(sys.argv[2],'w')); print(len(blocks),'blocks')
