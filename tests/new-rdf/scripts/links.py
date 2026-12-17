import requests, importlib.metadata as md
from requests.utils import parse_header_links
print("requests", md.version("requests"))
H = {
 "combined": '<https://example.org/>; rel="start", <https://example.org/index>; rel="index"',
 "star": "<https://example.org/t>; rel=\"x\"; title=\"plain\"; title*=UTF-8''%e2%82%ac%20rates",
 "starOnly": "<https://example.org/t>; rel=\"x\"; title*=UTF-8''%e2%82%ac%20rates",
}
for k, v in H.items():
    print("CASE", k, v); print("  requests.utils.parse_header_links:", parse_header_links(v))
