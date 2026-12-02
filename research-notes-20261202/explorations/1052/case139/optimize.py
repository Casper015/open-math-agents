"""Produce a queue copy with smaller kernel reductions. No Lean invocation."""
import ast
import json
from pathlib import Path
import re
from hashlib import sha256
from bisect import bisect_right

root = Path(__file__).resolve().parent
original = (root / 'Supplier487.lean').read_text()
target = root / 'optimized'
target.mkdir(exist_ok=True)
def numbers(name):
    m = re.search(r'private def '+name+r' : List ℕ :=\s*(\[[^\]]*\])', original, re.S)
    return ast.literal_eval(m[1])
values = numbers('smoothValues')
bases = sum((numbers(f'bases{i}') for i in range(43)), [])
assert values == sorted(set(values))
limit = 15000001
# 16 numbers per leaf is small enough to make membership a short list scan;
# the same leaves provide lower bounds for skipping entire blocks of products.
blocks = [values[start:start+16] for start in range(0,len(values),16)]

terms = '''
/- The next tree accelerates membership in the finite smooth-number table.
Every positive hit is proved to be a member. For checking whole products,
a block can be skipped when even its smallest element is too large. -/
private inductive LookupTree where
  | leaf (xs : List ℕ)
  | fork (pivot : ℕ) (left right : LookupTree)

private def elements : LookupTree → List ℕ
  | .leaf xs => xs
  | .fork _ left right => elements left ++ elements right

private def lookup : LookupTree → ℕ → Bool
  | .leaf xs, k => xs.contains k
  | .fork pivot left right, k =>
      if k < pivot then lookup left k else lookup right k

private theorem lookup_sound (t : LookupTree) (k : ℕ)
    (hit : lookup t k = true) : k ∈ elements t := by
  induction t with
  | leaf xs => exact List.contains_iff_mem.mp hit
  | fork pivot left right ihL ihR =>
    change k ∈ elements left ++ elements right
    by_cases lt : k < pivot
    · exact List.mem_append_left _ (ihL (by simpa only [lookup, if_pos lt] using hit))
    · exact List.mem_append_right _ (ihR (by simpa only [lookup, if_neg lt] using hit))
'''
for i, xs in enumerate(blocks):
    terms += f'\nprivate def block{i} : List ℕ := {xs}\n'
def tree(a,b):
    if b-a==1:
        return f'(.leaf block{a})'
    mid = (a+b)//2
    return f'(.fork {blocks[mid][0]} {tree(a,mid)} {tree(mid,b)})'
terms += '\nprivate def valueTree : LookupTree :=\n  '+tree(0,len(blocks))+'\n'
terms += '\nprivate def blocks : List (ℕ × List ℕ) :=\n  ['+',\n   '.join(f'({xs[0]},block{i})' for i,xs in enumerate(blocks))+']\n'
opts = 'set_option maxRecDepth 50000 in\nset_option maxHeartbeats 8000000 in\n'
terms += '\n'+opts+'''private theorem tableContents : elements valueTree = smoothValues := by decide +kernel

'''+opts+'''private theorem blockContents : blocks.flatMap Prod.snd = smoothValues := by decide +kernel

'''+opts+'''private theorem blockBounds : blocks.all (fun row =>
    row.2.all (fun j => decide (row.1 ≤ j))) = true := by decide +kernel

private def closeAt (p : ℕ) : Bool := blocks.all fun row =>
  decide (15000001 ≤ row.1*p) ||
    row.2.all fun j => decide (15000001 ≤ j*p) || lookup valueTree (j*p)

private theorem closeAt_sound (p : ℕ) (h : closeAt p = true) :
    smoothValues.all (fun j => decide (15000001 ≤ j*p) || smoothValues.contains (j*p)) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  rw [← blockContents] at hj
  obtain ⟨row, hr, hj⟩ := List.mem_flatMap.mp hj
  have checked := List.all_eq_true.mp h row hr
  rcases Bool.or_eq_true.mp checked with large | inside
  · have low := of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp blockBounds row hr) j hj)
    exact Bool.or_eq_true.mpr (Or.inl (decide_eq_true ((of_decide_eq_true large).trans
      (Nat.mul_le_mul_right p low))))
  · rcases Bool.or_eq_true.mp (List.all_eq_true.mp inside j hj) with large | hit
    · exact Bool.or_eq_true.mpr (Or.inl large)
    · have present := lookup_sound valueTree (j*p) hit
      rw [tableContents] at present
      exact Bool.or_eq_true.mpr (Or.inr (List.contains_iff_mem.mpr present))
'''
src = re.sub(r'private def closeAt \(p : ℕ\) : Bool :=[^\n]+', lambda _:terms.strip(), original, count=1)
old='cover multipliers smoothValues 15000001 (by decide) allClosed k hk hl h'
new='''cover multipliers smoothValues 15000001 (by decide)
    (List.all_eq_true.mpr (fun p hp => closeAt_sound p (List.all_eq_true.mp allClosed p hp))) k hk hl h'''
assert src.count(old)==1
src=src.replace(old,new)
# Most rows have a proper divisor and therefore need no prime-table membership scan.
old='''decide (x.1 ≤ 2) || universe139.contains (x.1-1) ||
      decide (1 < x.2 ∧ x.2 < x.1-1 ∧ x.2 ∣ x.1-1)'''
new='''decide (x.1 ≤ 2) || decide (1 < x.2 ∧ x.2 < x.1-1 ∧ x.2 ∣ x.1-1) ||
      universe139.contains (x.1-1)'''
assert src.count(old)==1
src=src.replace(old,new)
old='''rcases h with (low | yes) | ⟨hd, hlt, dvd⟩
  · have := hp.two_le; omega
  · exact yes
  · rcases (Nat.dvd_prime hp).mp dvd with he | he <;> omega'''
new='''rcases h with (low | ⟨hd, hlt, dvd⟩) | yes
  · have := hp.two_le; omega
  · rcases (Nat.dvd_prime hp).mp dvd with he | he <;> omega
  · exact yes'''
assert src.count(old)==1
src=src.replace(old,new)
(target/'Supplier487.lean').write_text(src)

# Replay the optimized lookup and block guards and count concrete reductions.
index={v:i+1 for i,v in enumerate(values)}
old_scans=0; leaf_scans=0; pivot_tests=0; skipped=0; included=0
for p in bases:
    for block in blocks:
        if block[0]*p>=limit:
            skipped+=1
            assert block[-1]>=block[0] and all(block[0]<=v for v in block)
            continue
        included+=len(block)
        for j in block:
            k=j*p
            if k>=limit:continue
            old_scans+=index[k]
            lo=0;hi=len(blocks)
            while hi-lo>1:
                m=(lo+hi)//2;pivot_tests+=1
                if k<blocks[m][0]: hi=m
                else: lo=m
            leaf_scans+=blocks[lo].index(k)+1
stats=dict(sourceSHA256=sha256(src.encode()).hexdigest(),numberOfBlocks=len(blocks),pairsBefore=len(values)*len(bases),blockBoundsTested=len(blocks)*len(bases),blocksSkipped=skipped,pairsVisitedAfter= included,oldLinearMembershipComparisons=old_scans,pivotComparisons=pivot_tests,leafComparisons=leaf_scans)
(target/'lookup-work.json').write_text(json.dumps(stats,indent=2)+'\n')
print(stats)
