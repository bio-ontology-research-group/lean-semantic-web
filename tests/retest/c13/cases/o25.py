import sys,shutil,os,json
from rocrate.rocrate import ROCrate
port=sys.argv[1]; out='./cases/o25/attached'
shutil.rmtree(out,ignore_errors=True)
c=ROCrate()
c.root_dataset['name']='detached-to-attached test'
url=f'http://127.0.0.1:{port}/other.txt'
c.add_file(url,dest_path='other.txt',fetch_remote=True,properties={'name':'Web file','encodingFormat':'text/plain'})
c.write(out)
print(sorted(os.listdir(out)))
for e in json.load(open(out+'/ro-crate-metadata.json'))['@graph']:
    if e['@id'] in ('other.txt',url) : print(json.dumps(e))
print('file content present:',open(out+'/other.txt').read().strip())
