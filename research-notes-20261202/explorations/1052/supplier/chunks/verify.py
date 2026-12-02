"""Offline graph, data and signature checks. Never invokes a compiler or the cloud."""
import argparse
import ast
import hashlib
import json
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
import re
import sys
sys.dont_write_bytecode = True
import job

s = Path(__file__).resolve().parent
src = s/"src"
manifest = json.loads((s/"modules.json").read_text())
def text(name):
    return (src/job.module_path("SupplierChunks."+name, ".lean")).read_text()
def numbers(source, name):
    return ast.literal_eval(re.search(r'^def '+name+r' : List ℕ :=\s*(\[[^\]]*\])',source,re.M|re.S)[1])
def prime(p):
    return p >= 2 and all(p % d for d in range(2,isqrt(p)+1))
def check_branch(branch,N,expected_cases):
    def read(m):return text(branch+"."+m)
    univ=numbers(read("Universe"),"universe139")
    wp=set(numbers(read("CutSpec"),"witnessPrimes"))
    bases_src=read("Bases")
    multi=sum((numbers(bases_src,f"bases{i}") for i in range(len(re.findall(r'^def bases\d+',bases_src,re.M)))),[])
    assert all(prime(p) for p in wp|set(univ)|set(multi))
    values=[];chunks={};factor_values=[];ordered_segments=[]
    folder=src/"SupplierChunks"/branch
    for g,file in enumerate(sorted(folder.glob("Values*.lean"))):
        val=file.read_text()
        blocks=re.findall(r'^def block(\d+) : List ℕ := (\[[^\]]*\])',val,re.M)
        pairs=re.search(r'def segment'+str(g)+r' : List \(ℕ × List ℕ\) := (\[.*?\])',val)[1]
        ids=[]
        for k,nums in blocks:
            assert int(k)==len(chunks)
            chunk=ast.literal_eval(nums);chunks[int(k)]=chunk
            values.extend(chunk);ids.append(int(k))
        expected=[(min(chunks[k]),k) for k in ids]
        assert expected==[(int(x),int(k)) for x,k in re.findall(r'\((\d+),block(\d+)\)',pairs)]
        factors=numbers(read(f"PrimeRows{g:02}"), f"factors{g}")
        assert len(factors)==sum(len(chunks[k]) for k in ids)
        factor_values.extend(factors)
        ordered_segments.append(f"segment{g}")
    assert sorted(set(values))==values and values[0]==1
    table=read("Table")
    segs=table.split("def blocks :",1)[1].split("def smoothValues",1)[0]
    assert re.findall(r'segment\d+',segs)==ordered_segments
    tokens=iter(re.findall(r'\.leaf|\.fork|block\d+|\d+',table.split("def valueTree :",1)[1].split("def closeAt",1)[0]))
    def parse():
        kind=next(tokens)
        if kind==".leaf":
            return chunks[int(next(tokens)[5:])]
        assert kind==".fork"
        pivot=int(next(tokens));left=parse();right=parse()
        assert max(left)<pivot==min(right)
        return left+right
    assert parse()==values and next(tokens,None) is None
    V=set(values)
    for p in multi: assert all(p*k in V for k in values if p*k <= N)
    assert all(v<=2 or v-1 in univ or 1<d<v-1 and (v-1)%d==0 for v,d in zip(values,factor_values))
    assert set(univ)-({3,5,7} if branch=="Small" else {3,5,7,31,277,487})<=set(multi)
    caps=[]
    for file in sorted(folder.glob("Case*.lean")):
        t=file.read_text()
        a,b,keep,rows=map(ast.literal_eval,re.search(
            r': Cut where\s*present := (\[[^\]]*\])\s*absent := (\[[^\]]*\])\s*keep := (\[[^\]]*\])\s*witnesses := (\[[^\]]*\])',t,re.S).groups())
        assert len(rows)==len(univ)
        for p,(q,r) in zip(univ,rows):
            assert (p in keep or p in b or q in wp and q not in (2,17) and (p+1)%q==0 and
                    (q<p and q not in keep or (p+1)%(q*q)==0 or r in a and r!=p and (r+1)%q==0))
        cap=(1+Fraction(1,2**20))*(1+Fraction(1,17**4))*Fraction(prod(x+1 for x in keep),prod(keep))*Fraction(N+1,N-1)**len(keep)*Fraction(N+1,N-3)**5*Fraction(17**5,17**5-5)
        assert cap<2
        caps.append(cap)
    assert len(caps)==expected_cases
    print(f"{branch}: {len(values)} smooth values, {len(univ)} candidate primes, {len(caps)} certified inequalities, all strictly below 2.")
def verify():
    ordered=job.dependency_order(src,[job.SPLIT,job.FINAL])
    assert "Mathlib.Data.Finset.Basic" in manifest["SupplierChunks.Shared.Types"]["imports"], (
        "Shared.Types defines Rules over Finset and needs its Finset import"
    )
    assert set(manifest)=={n for n,_,_ in ordered}
    assert set(src.rglob("*.lean"))=={p for _,p,_ in ordered}
    finaltext="\n".join(text(n) for n in ["Small.Result","Large.Result","Triple","Final"])
    for name,path,imports in ordered:
        d=manifest[name]
        assert d["sha256"]==job.hash_file(path) and d["imports"]==imports and d["path"]==str(path.relative_to(src))
        assert not {"SupplierSplit","Supplier487"}.intersection(imports)
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b",path.read_text())
    assert not re.search(r"decide\s*\+kernel",finaltext)
    # When checked alongside the two source files, compare public theorem signatures exactly.
    for file in ["SupplierSplit.lean","Supplier487.lean"]:
        orig=s.parent/file
        if not orig.is_file():continue
        for decl in re.findall(r'^theorem (OMA\.case139_\w+|obstruction)\b',orig.read_text(),re.M):
            pat=r'^theorem '+re.escape(decl)+r'\b[\s\S]*? := by'
            assert re.search(pat,orig.read_text(),re.M)[0]==re.search(pat,finaltext,re.M)[0]
    check_branch("Small",200000,10)
    check_branch("Large",15000000,17)
    print(f"{len(ordered)} verified module hashes in a complete acyclic graph.")
if __name__=="__main__":
    verify()
