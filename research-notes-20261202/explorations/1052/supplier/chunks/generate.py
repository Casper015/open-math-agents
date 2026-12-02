"""Split the two supplied round-three Lean sources without invoking Lean."""
import ast
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = HERE / "src"
LIB = "SupplierChunks"
SHARED = "OMA.Supplier139Shared"
SMALL_NS = "OMA.Surviving139"
LARGE_NS = "OMA.ThirdSupplier139"
OPTIONS = "set_option maxRecDepth 50000 in\nset_option maxHeartbeats 8000000 in\n"
NAT = "Mathlib.Data.Nat.Prime.Basic"
PROD = "Mathlib.Algebra.BigOperators.Group.Finset.Basic"
NORM = "Mathlib.Tactic.NormNum.Prime"
a = (HERE.parent / "SupplierSplit.lean").read_text()
b = (HERE.parent / "Supplier487.lean").read_text()
parent_import = a.splitlines()[0].split()[1]
ancestor = a.split("open Finset\nopen ", 1)[1].splitlines()[0]
assert b.startswith("import SupplierSplit\n")
manifest = {}

def between(s, start, end):
    i = s.index(start)
    return s[i:s.index(end, i + len(start))].rstrip()

def declaration(s, start, end):
    # Attach options explicitly in the calling module, never leave them dangling.
    return re.sub(r'(\nset_option [^\n]+ in)+\s*$', '', between(s, start, end))

def public(s):
    return re.sub(r'^private (?=def |theorem |structure |inductive |instance )', '', s, flags=re.M)

def put(name, imports, body, ns=None, opens=()):
    module = LIB + "." + name
    path = SRC.joinpath(*module.split(".")).with_suffix(".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    full = "\n".join("import "+m for m in dict.fromkeys(imports)) + "\n\n"
    if ns:
        full += f"namespace {ns}\n"
    if opens:
        full += "\n".join("open "+x for x in opens) + "\n"
    full += "\n" + public(body.strip()) + "\n"
    if ns:
        full += f"\nend {ns}\n"
    path.write_text(full)
    assert module not in manifest
    manifest[module] = dict(path=str(path.relative_to(SRC)), imports=list(dict.fromkeys(imports)),
                            sha256=hashlib.sha256(full.encode()).hexdigest())
    return module

def vals(s, name):
    return ast.literal_eval(re.search(r'private def '+name+r' : List ℕ :=\s*(\[[^\]]*\])', s, re.S)[1])

def groups(xs, n):
    return [xs[i:i+n] for i in range(0,len(xs),n)]

def append(names):
    return " ++ (".join(names) + ")"*(len(names)-1)

def guarded_forall(name, specs):
    """Join independently checked groups, using only already proved results."""
    return "  simp only ["+name+", List.all_append, "+", ".join(specs)+", Bool.and_self]"

def rcases_groups(names, apply):
    return "  rcases h with " + " | ".join(["h"]*len(names))+"\n"+"\n".join("  · "+apply(n) for n in names)

def shared_modules():
    modules={}
    for name, start, end, needs in [
        ("Telescope","private theorem telescope","private theorem smooth_tail",[]),
        ("SmoothTail","private theorem smooth_tail","private theorem balance_q",["Telescope"]),
        ("Balance","private theorem balance_q","private theorem upper_tail",[]),
        ("UpperTail","private theorem upper_tail","private theorem cover",["SmoothTail"]),
    ]:
        text=declaration(a,start,end)
        assert text == declaration(b,start,end)
        needs_ancestor = name in ("UpperTail","SmoothTail")
        ancestor_module = ancestor.replace("OMA.", "OMAReductions.", 1)
        dependencies = [ancestor_module] if needs_ancestor else ["Mathlib"]
        modules[name]=put("Shared."+name,dependencies+[modules[n] for n in needs],text,SHARED,
                          ("Finset",ancestor) if needs_ancestor else ("Finset",))
    cover=put("Shared.Cover", [NAT,"Mathlib.Tactic.Linarith","Mathlib.Tactic.ByContra"],declaration(a,"private theorem cover","private def universe139"),SHARED)
    lookup=put("Shared.Lookup",["Mathlib.Data.Nat.Notation"],declaration(b,"private inductive LookupTree","private def block0"),SHARED)
    types=put("Shared.Types",[NAT,"Mathlib.Data.Finset.Basic"],declaration(a,"private structure Rules","private theorem baseList")+"\n\n"+
              declaration(a,"private structure Cut","private def witnessPrimes"),SHARED)
    # The positive cases and the proper-divisor cases are both checked by the kernel.
    rows=put("Shared.PrimeRows",[NAT],"""
theorem primeRows_sound (U xs factors : List ℕ)
    (keys : (xs.zip factors).map Prod.fst = xs)
    (check : (xs.zip factors).all (fun x => decide (x.1 ≤ 2) ||
        decide (1 < x.2 ∧ x.2 < x.1-1 ∧ x.2 ∣ x.1-1) || U.contains (x.1-1)) = true)
    {v : ℕ} (hv : v ∈ xs) (hp : (v-1).Prime) : v-1 ∈ U := by
  rw [← keys, List.mem_map] at hv
  obtain ⟨⟨w,d⟩, hrow, rfl⟩ := hv
  have h := List.all_eq_true.mp check _ hrow
  simp only [Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
  rcases h with (low | ⟨hd,hlt,dvd⟩) | yes
  · have := hp.two_le; omega
  · rcases (Nat.dvd_prime hp).mp dvd with he | he <;> omega
  · exact yes
""",SHARED)
    return modules|dict(Cover=cover,Lookup=lookup,Types=types,PrimeRows=rows)

common=shared_modules()
def branch(src, branch, ns, N):
    def emit(local, imports, body, opens=()):
        return put(branch+"."+local,imports,body,ns,opens)
    universe=vals(src,"universe139")
    values=vals(src,"smoothValues")
    factors=vals(src,"properFactors")
    if branch=="Small":
        multipliers=vals(src,"multipliers")
    else:
        multipliers=sum((vals(src,f"bases{i}") for i in range(43)),[])
    primes=vals(src,"witnessPrimes")
    assert len(factors)==len(values) and values==sorted(set(values))
    basics=emit("Universe",["Mathlib.Data.Nat.Notation"],"def universe139 : List ℕ := "+str(universe))
    cutspec=emit("CutSpec",[common["Types"], basics,PROD],
        "def witnessPrimes : List ℕ := "+str(primes)+"\n\n"+
        declaration(src,"private def checkRow","private def ceiling")+"\n\n"+
        declaration(src,"private def cross (","private theorem cross_sound").replace(
            "private instance (V", "instance crossDecidable (V")+"\n\n"+
        declaration(src,"private def certified","private theorem impossible"),(SHARED,"Finset"))

    # The tree and both interval branches use identical, sorted 16-number leaves.
    blocks=groups(values,16)
    batch_indices=groups(list(range(len(blocks))),12)
    data_mods=[]; row_mods=[]
    for g, indices in enumerate(batch_indices):
        labels=[f"block{i}" for i in indices]
        ds="\n\n".join(f"def {label} : List ℕ := {blocks[i]}" for i,label in zip(indices,labels))
        pairs=", ".join(f"({blocks[i][0]},block{i})" for i in indices)
        ds+=f"\n\ndef segment{g} : List (ℕ × List ℕ) := [{pairs}]"
        dm=emit(f"Values{g:02}",["Mathlib.Data.Nat.Notation"],ds)
        data_mods.append(dm)
        fac=factors[indices[0]*16:(indices[-1]+1)*16]
        seg=f"segment{g}.flatMap Prod.snd"
        rm=emit(f"PrimeRows{g:02}",[dm,basics,common["PrimeRows"]],
            f"private def factors{g} : List ℕ := {fac}\n\n"+OPTIONS+
            f"theorem rows{g} {{v : ℕ}} (hv : v ∈ {seg}) (hp : (v-1).Prime) : v-1 ∈ universe139 :=\n"
            f"  {SHARED}.primeRows_sound universe139 ({seg}) factors{g}\n"
            "    (by decide +kernel) (by decide +kernel) hv hp")
        row_mods.append(rm)
    def tree(lo,hi):
        if hi-lo==1: return f"(.leaf block{lo})"
        mid=(lo+hi)//2
        return f"(.fork {blocks[mid][0]} {tree(lo,mid)} {tree(mid,hi)})"
    br=emit("Table",data_mods+[common["Lookup"]],
        "def blocks : List (ℕ × List ℕ) :=\n  "+append([f"segment{i}" for i in range(len(data_mods))])+
        "\n\ndef smoothValues : List ℕ := blocks.flatMap Prod.snd\n\n"
        +"def valueTree : LookupTree :=\n  "+tree(0,len(blocks))+"\n\n"
        +f"def closeAt (p : ℕ) : Bool := blocks.all fun row =>\n  decide ({N+1} ≤ row.1*p) ||\n"
        +f"    row.2.all fun j => decide ({N+1} ≤ j*p) || lookup valueTree (j*p)",(SHARED,))
    tc=emit("TreeEquality",[br],OPTIONS+"theorem tableContents : elements valueTree = smoothValues := by decide +kernel",(SHARED,))
    bc=emit("BlockBounds",[br],OPTIONS+"theorem blockBounds : blocks.all (fun row =>\n"
            "    row.2.all (fun j => decide (row.1 ≤ j))) = true := by decide +kernel")
    cs=declaration(b,"private theorem closeAt_sound","private theorem close0").replace("15000001",str(N+1)).replace(
        "rw [← blockContents] at hj","change j ∈ blocks.flatMap Prod.snd at hj")
    cs=cs.replace("Bool.or_eq_true.mp", "Bool.or_eq_true_iff.mp").replace(
        "Bool.or_eq_true.mpr", "Bool.or_eq_true_iff.mpr").replace(
        "have low := of_decide_eq_true", "have low : row.1 ≤ j := of_decide_eq_true").replace(
        "(of_decide_eq_true large).trans", "Nat.le_trans (of_decide_eq_true large)").replace(
        "have checked := List.all_eq_true.mp h row hr",
        f"have checked : (decide ({N+1} ≤ row.1*p) || row.2.all (fun j => decide ({N+1} ≤ j*p) || lookup valueTree (j*p))) = true :=\n    List.all_eq_true.mp h row hr")
    closure_proof=emit("ClosureSound",[tc,bc],cs,(SHARED,))
    bases=groups(multipliers,6)
    base_defs=emit("Bases",["Mathlib.Data.Nat.Notation"],
        "\n\n".join(f"def bases{i} : List ℕ := {v}" for i,v in enumerate(bases))+
        "\n\ndef multipliers : List ℕ :=\n  "+append([f"bases{i}" for i in range(len(bases))]))
    close_mods=[]
    for i in range(len(bases)):
        close_mods.append(emit(f"Closure{i:02}",[base_defs,br],OPTIONS+
            f"theorem close{i} : bases{i}.all closeAt = true := by decide +kernel"))
    smooth=emit("SmoothCover",[closure_proof,common["Cover"]]+close_mods,
        "theorem allClosed : multipliers.all closeAt = true := by\n"+
        guarded_forall("multipliers",[f"close{i}" for i in range(len(bases))])+"\n\n"+
        f"theorem smoothCover {{k : ℕ}} (hk : 0 < k) (hl : k < {N+1})\n"
        f"    (h : ∀ q, q.Prime → q ∣ k → q ∈ multipliers) : k ∈ smoothValues :=\n"
        f"  {SHARED}.cover multipliers smoothValues {N+1} (by decide)\n"
        "    (List.all_eq_true.mpr (fun p hp => closeAt_sound p (List.all_eq_true.mp allClosed p hp))) k hk hl h")
    agg_rows=emit("AllPrimeRows",row_mods+[br],
        "theorem primeRow {v : ℕ} (h : v ∈ smoothValues) (hp : (v-1).Prime) : v-1 ∈ universe139 := by\n"
        "  simp only [smoothValues, blocks, List.flatMap_append, List.mem_append] at h\n"+
        rcases_groups(range(len(row_mods)),lambda i:f"exact rows{i} h hp"))
    base=declaration(src,"private theorem baseList","private structure Cut")
    m=re.search(r'      have row : (.*?) := by decide \+kernel',base)
    assert m
    rule_cert=emit("AllowedBases",[basics,base_defs],OPTIONS+"theorem allowedBases : "+m[1]+" := by decide +kernel")
    base=base[:m.start()]+base[m.end():]
    base=base.replace('      apply row q small','      apply allowedBases q small')
    base_module=emit("Support",[common["Types"],parent_import,smooth,agg_rows,rule_cert],
                     OPTIONS+base,(SHARED,ancestor))
    # Split the less trivial prime decisions; norm_num never handles all 71 in one process.
    prime_groups=groups(primes,5); prime_mods=[]
    for i,v in enumerate(prime_groups):
        body=f"def primeGroup{i} : List ℕ := {v}\n\n"+OPTIONS+f"theorem primeGroup{i}Ok {{q : ℕ}} (h : q ∈ primeGroup{i}) : q.Prime := by\n"
        body+=f"  simp only [primeGroup{i}, List.mem_cons, List.not_mem_nil, or_false] at h\n"
        body+="  rcases h with "+" | ".join(["rfl"]*len(v))+" <;> norm_num"
        prime_mods.append(emit(f"WitnessPrimes{i:02}",[NORM,NAT],body))
    wp=emit("WitnessPrimes",[cutspec]+prime_mods,OPTIONS+
        "theorem witnessPrime {q : ℕ} (h : q ∈ witnessPrimes) : q.Prime := by\n"
        "  have eq : witnessPrimes = "+append([f"primeGroup{i}" for i in range(len(prime_groups))])+" := by decide +kernel\n"
        "  rw [eq] at h\n  simp only [List.mem_append] at h\n"+
        rcases_groups(range(len(prime_groups)),lambda i:f"exact primeGroup{i}Ok h"))
    sound=emit("Inequality",[cutspec,"Mathlib"],
        declaration(src,"private def ceiling","private def cross (")+"\n\n"+
        declaration(src,"private theorem cross_sound","private def certified"),("Finset",))
    first_cut = "private def "+("ban277and541" if branch=="Small" else "case1 :")
    impossible=emit("Impossible",[wp,sound,common["UpperTail"],common["Balance"]],
        declaration(src,"private theorem impossible",first_cut),(SHARED,"Finset"))
    tail=src[src.index(first_cut):src.index("end "+ns+"\n")]
    starts=list(re.finditer(r'^private def (\w+) : Cut where$',tail,re.M))
    case_mods=[]
    for i,item in enumerate(starts):
        chunk=tail[item.start():(starts[i+1].start() if i+1<len(starts) else len(tail))]
        case_mods.append(emit(f"Case{i+1:02}",[cutspec],chunk,(SHARED,)))
    body=src.split("end "+ns+"\n",1)[1]
    if branch=="Large":
        body=declaration(body,"open "+ns,"theorem OMA.case139_triple_split")
    mod=put(branch+".Result",[base_module,impossible]+case_mods,
        "open "+SHARED+" (Rules)\n"+body)
    return mod

small_mod=branch(a,"Small",SMALL_NS,200000)
large_mod=branch(b,"Large",LARGE_NS,15000000)
triple=put("Triple",[small_mod,large_mod],declaration(b,"theorem OMA.case139_triple_split","namespace "+LARGE_NS+"\nopen Finset\nopen "+ancestor.split('_H2_')[0]+" (prod_eq_two_mul)"))
final_body=b[b.rindex("namespace "+LARGE_NS):].split("#print axioms")[0].strip()
# Project-local proof namespace declarations are unchanged. The two analytic
# dependencies moved to the shared namespace; OMA's public names remain exact.
final_numbers=put("FinalNumbers",[PROD,"Mathlib.Data.Rat.Cast.Order"],"""
def forced : Finset ℕ := {3,5,7,31,61,67,127,139,271}
def threeMore := insert 487 (insert 541 (insert 577 forced))
def fourMore := insert 277 threeMore
theorem basePower : 2 * 2^26 ∣ ∏ p ∈ forced, (p+1) := by decide +kernel
theorem extraPower : 2 * 2^31 ∣ ∏ p ∈ threeMore, (p+1) := by decide +kernel
theorem aboveTwo : 2 < ∏ p ∈ fourMore, (1+1/(p:ℚ)) := by decide +kernel
""","OMA.Supplier139FinalNumbers",("Finset",))
final_body=final_body.replace("(fun _ h => simple (SS h)) (by decide +kernel)",
    "(fun _ h => simple (SS h)) OMA.Supplier139FinalNumbers.basePower").replace(
    "(fun _ h => simple (tp h)) (by decide +kernel)",
    "(fun _ h => simple (tp h)) OMA.Supplier139FinalNumbers.extraPower").replace(
    "have above : 2 < ∏ p ∈ V,W p := by decide +kernel",
    "have above : 2 < ∏ p ∈ V,W p := OMA.Supplier139FinalNumbers.aboveTwo")
assert "decide +kernel" not in final_body
final_mod=put("Final",[triple,common["Balance"],final_numbers],"open "+SHARED+" (balance_q)\n"+final_body)
small_audit=put("AuditSplit",[small_mod],"#print axioms OMA.case139_supplier_split")
final_audit=put("Audit",[final_mod],"""#print axioms OMA.case139_supplier_split
#print axioms OMA.case139_must_277_or_487
#print axioms OMA.case139_triple_split
#print axioms OMA.ThirdSupplier139.obstruction""")
manifest_path = HERE / "modules.json"
manifest_path.write_text(json.dumps(manifest,indent=2)+"\n")
print(f"{len(manifest)} modules: {small_audit}, {final_audit}")
