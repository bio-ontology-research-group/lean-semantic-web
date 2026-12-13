import {parseTemplate} from 'url-template'; import UriTemplate from 'uri-templates'; import lite from 'uri-template-lite';
const T = ["http://example.com/it's/{x}", "http://example.com/{x}'s", "http://example.com/a(b)*+,;={x}", "http://example.com/it\"s/{x}"];
for (const t of T) {
  console.log("TEMPLATE", t);
  try { console.log("  url-template:", parseTemplate(t).expand({x:"a b"})); } catch(e){ console.log("  url-template ERROR", e.message); }
  try { console.log("  uri-templates:", new UriTemplate(t).fill({x:"a b"})); } catch(e){ console.log("  uri-templates ERROR", e.message); }
  try { console.log("  uri-template-lite:", lite.expand(t, {x:"a b"})); } catch(e){ console.log("  uri-template-lite ERROR", e.message); }
}
