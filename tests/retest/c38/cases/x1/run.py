from types import SimpleNamespace as NS
from linkml_runtime.utils.eval_utils import eval_expr
i = NS(id="SSN:123", height=NS(value=180, unit="cm"),
       relationships=[NS(related_to="SSN:456"), NS(related_to="SSN:789")])
tests = ["i", "i.id", "i.height", "i.height.unit", "i.relationships[0]", "i.relationships[0].related_to",
         'i.relationships["SSN:456"]', "i.relationships.related_to"]
for t in tests:
    try: r = eval_expr(t, i=i)
    except Exception as e: r = "ERROR %s: %s" % (type(e).__name__, str(e)[:80])
    print("%-34s -> %s" % (t, r))
