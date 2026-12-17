import re,html,sys
# usage: extract_ex.py file.html N  -> prints text of "Example N" exactly as printed (tags removed, entities decoded once)
t=open(sys.argv[1],encoding='utf8').read(); n=sys.argv[2]
m=re.search(r'<span>Example '+n+r'</span></div>\s*<pre[^>]*>(.*?)</pre>',t,re.S)
s=re.sub(r'<[^>]+>','',m.group(1)); print(html.unescape(s))
