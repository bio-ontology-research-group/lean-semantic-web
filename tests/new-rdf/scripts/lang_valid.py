import language_tags, sys
from language_tags import tags
print("language_tags", language_tags.__name__)
for t in ["zh-cmn-yue", "zh-yue", "zh-cmn-Hans-CN", "en-GB-oed", "zh-cmn", "en-xx", "de-DE-1901-1901"]:
    tg = tags.tag(t)
    print(t, "valid=%s" % tg.valid, "errors=%s" % [e.message if hasattr(e,'message') else str(e) for e in tg.errors] if not tg.valid else "")
