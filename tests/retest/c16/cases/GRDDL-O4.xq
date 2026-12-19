declare namespace h="http://www.w3.org/1999/xhtml";
for $e in //h:a[tokenize(normalize-space(@rel),'[ \t\r\n]+') = "transformation"] return string($e/@href)
