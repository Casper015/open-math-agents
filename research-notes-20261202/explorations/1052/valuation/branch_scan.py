import pathlib,re
P=pathlib.Path
root=P('work/oma')
def hs():
 for f in [*(root/'reductions').glob('Erdos1052*'),*P('work/round3/valuation/upstream-changes/reductions').glob('Erdos1052*')]:
  text=f.read_text()
  for m in re.finditer(r'^(?:noncomputable )?def (H\d+) *:\s*Prop\s*:=\s*([^\n]*(?:(?:\n(?!\s*\n))[^\n]*)*)',text,re.M):
   h=m[1];p=(root/'proofs')/(f.stem+'.'+h+'.lean')
   if p.exists():continue
   yield f,h,m[2]
if __name__=='__main__':
 for f,h,t in hs():
  if len(f.name)>69:continue
  if 'primeFactors' in t and (re.search(r'primeFactors.{0,6}\\|\\.{0,22}primeFactors|¬\s*\(?\s*\w+\s*∣\s*\(?\s*2\s*\^',t) or re.search(r'offSeed|nonSeed|outsideSeed|exterior',t,re.I)):
   print(f.stem+'.'+h,' '.join(t.split())[:260])
