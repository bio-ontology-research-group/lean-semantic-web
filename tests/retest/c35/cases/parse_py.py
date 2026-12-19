import json,sys,platform
print("python",platform.python_version())
for f in sys.argv[1:]:
    try:
        json.load(open(f)); print(f,"parsed")
    except Exception as e: print(f,type(e).__name__,e)
