import sys,re,html,json
src=open(sys.argv[1],encoding='utf8').read()
ex=[]
for m in re.finditer(r'<div class="example"[^>]*>(.*?)</pre>',src,re.S):
    blk=m.group(1)
    num=re.search(r'Example<bdi>\s*(\d+)',blk)
    title=re.search(r'class="example-title">(.*?)</span>',blk,re.S)
    pre=blk.split('<pre',1)[1].split('>',1)[1] if '<pre' in blk else ''
    pre=re.sub(r'<span class="comment">.*?</span>','',pre,flags=re.S)   # drop printed comments
    code=html.unescape(re.sub(r'<[^>]+>','',pre))
    ex.append({'n':int(num.group(1)) if num else None,'title':html.unescape(title.group(1)).strip() if title else '','code':code})
json.dump(ex,open(sys.argv[2],'w'),indent=1)
for e in ex: print(e['n'],e['title'][:80])
