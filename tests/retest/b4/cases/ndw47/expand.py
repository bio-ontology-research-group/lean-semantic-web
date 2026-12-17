# Expand the CSVW Model Example 5 template "/csvm?file={url}" with url = http://example.org/south-west/devon.csv
import uritemplate, uri_template
T = "/csvm?file={url}"
V = {"url": "http://example.org/south-west/devon.csv"}
print("document text shows: http://example.org/csvm?file=http://example.org/south-west/devon.csv.json")
print("uritemplate", uritemplate.__version__ if hasattr(uritemplate,'__version__') else '4.2.0', ":", uritemplate.expand(T, V))
print("uri-template 1.3.0 :", uri_template.URITemplate(T).expand(**V))
