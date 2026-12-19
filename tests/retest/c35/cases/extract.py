import sys,re,html
from html.parser import HTMLParser
# print all <pre> / examples with ids from a spec html
src=open(sys.argv[1],encoding='utf8').read()
n=0
for m in re.finditer(r'<(div|pre)[^>]*class="[^"]*example[^"]*"[^>]*>(.*?)</\1>',src,re.S):
    pass
for m in re.finditer(r'<div class="example-title[^>]*>(.*?)</div>\s*(<pre.*?</pre>)',src,re.S):
    t=re.sub('<[^>]+>','',m.group(1)); body=html.unescape(re.sub('<[^>]+>','',m.group(2)))
    print("#### ",t.strip()); print(body); 
