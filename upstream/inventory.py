from pathlib import Path
from collections import Counter
import re, hashlib
root=Path('proof')
src=root/'Migrated/lsernau/grh-lean/grh_show_term/src'
built=root/'.lake/build/lib/lean'
files={p.relative_to(d).with_suffix('').as_posix():p for d,a in [(root,root/'Conjectures'),(src,src)] for p in a.rglob('*.lean')}
compiled={p.relative_to(built).with_suffix('').as_posix() for p in built.rglob('*.olean')}
print(len(files),Counter(m.split('/')[0] for m in files))
print(len(compiled),'compiled, missing',len(files.keys()-compiled),'extra',compiled-files.keys())
print('first missing',sorted(files.keys()-compiled)[:3])
tokens=re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"|\b(?:axiom|sorry|admit|sorryAx|native_decide|ofReduceBool|ofReduceNat|unsafe|run_cmd|initialize|implemented_by|extern|trustCompiler)\b')
lines=0
hits=0
hashes=[]
for m,p in sorted(files.items()):
    s=p.read_text(encoding='utf8')
    hashes.append(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(root).as_posix())
    lines+=len(s.splitlines())
    start=0
    while match:=tokens.search(s,start):
        tok=match[0]
        start=match.end()
        if tok=='/-':
            depth=1
            for mark in re.compile(r'/-|-/').finditer(s,start):
                depth+=1 if mark[0]=='/-' else -1
                start=mark.end()
                if depth==0: break
            assert depth==0,m
        elif not tok.startswith(('--','"')):
            print(m,s.count('\n',0,start)+1,tok)
            hits+=1
Path('sources.sha256').write_bytes(('\n'.join(hashes)+'\n').encode())
print('lines',lines,'token hits',hits,'source list SHA256',hashlib.sha256(Path('sources.sha256').read_bytes()).hexdigest())
