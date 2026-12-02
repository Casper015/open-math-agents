from pathlib import Path
from math import isqrt
root=Path(__file__).resolve().parent
work=root.parents[1]
old=(work/'round2/powerful/Powerful.lean').read_text()
header=old.split('-- The alternating cofactor')[0].replace('namespace Erdos1052.Powerful','namespace Erdos1052.RepeatedFive')
header=header.replace('/-! Restrictions on odd prime-power components of an even unitary perfect number. -/','/-! Explicit exclusions for the odd exponent of a sole repeated odd prime base 5. -/')
rows={
 2011:[241321,120661,60331,15083],2053:[5382967,672871,241,11],
 2269:[122527,547,137],2281:[2600341,41941,67,17],2293:[687901,343951,83],
 2377:[1155223,421,211,53],2473:[10386601,5193301,32869,173],
 2551:[459181,229591,11],2617:[2351688541,167977753,76423,41],
 907**2:[27970067],937**2:[566846637347],991**2:[100172263,29]}
def pp(n):return n>1 and all(n%d for d in range(2,isqrt(n)+1))
for d,path in rows.items():
 assert pow(5,d,path[0])==path[0]-1
 assert all(pp(r) and r not in [2,5] for r in path)
 assert path[-1]%3==2
 assert all((a+1)%b==0 for a,b in zip(path,path[1:]))
s=header+'''
private theorem in_support {n r : ℕ} (hn : IsUnitaryPerfect n) (hr : r.Prime)
    (hr2 : r ≠ 2) (h : r ∣ 2*n) : r ∈ n.primeFactors := by
  exact Nat.mem_primeFactors.mpr ⟨hr, (hr.dvd_mul.mp h).resolve_left
    (fun H => hr2 (((Nat.dvd_prime Nat.prime_two).mp H).resolve_left hr.ne_one)), hn.2.ne'⟩

private theorem seed_dvd {r d : ℕ} (h : (5 : ZMod r)^d + 1 = 0) : r ∣ 5^d+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using h

/-- No listed integer divides the exponent of 5. All other odd primes may be
arbitrarily large, and the binary exponent is unrestricted. -/
set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
theorem excluded_divisors {n : ℕ} (hn : IsUnitaryPerfect n)
    (onlyFive : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (ho : Odd (n.factorization 5)) :
    ∀ d ∈ (['''+', '.join(str(x) for x in rows)+'''] : List ℕ),
      ¬ d ∣ n.factorization 5 := by
  have H5 := (onlyFive 5).mpr rfl
  have mem5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_five, (show 5 ∣ 5^2 by decide).trans H5.2.2, hn.2.ne'⟩
  have h9 : ¬ 9 ∣ n := fun H => by
    have bad := (onlyFive 3).mp ⟨Nat.prime_three, by decide, H⟩
    omega
  have simple {r : ℕ} (hr : r ∈ n.primeFactors) (r2 : r ≠ 2) (r5 : r ≠ 5) :
      n.factorization r = 1 := by
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra h
    have hd := (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2 ≤ n.factorization r by omega)
    exact r5 ((onlyFive r).mp ⟨pr, r2, hd⟩)
  have seed {d r : ℕ} (h : d ∣ n.factorization 5) (pr : r.Prime) (r2 : r ≠ 2)
      (hd : r ∣ 5^d+1) : r ∈ n.primeFactors := by
    obtain ⟨j,hj⟩ := h
    have oj := (Nat.odd_mul.mp (hj ▸ ho : Odd (d*j))).2
    have lift : 5^d+1 ∣ 5^n.factorization 5+1 := by
      rw [hj, pow_mul]; exact odd_shift_dvd _ oj
    exact in_support hn pr r2 (hd.trans (lift.trans (component_shift hn mem5)))
  have step {r q : ℕ} (hr : r ∈ n.primeFactors) (r2 : r ≠ 2) (r5 : r ≠ 5)
      (pq : q.Prime) (q2 : q ≠ 2) (hd : q ∣ r+1) : q ∈ n.primeFactors := by
    have H := component_shift hn hr
    rw [simple hr r2 r5, pow_one] at H
    exact in_support hn pq q2 (hd.trans H)
  have bad {r : ℕ} (hr : r ∈ n.primeFactors) (r2 : r ≠ 2) (r5 : r ≠ 5)
      (r3 : r%3=2) : False := by
    have hodd : Odd (n.factorization r) := by rw [simple hr r2 r5]; decide
    exact r5 (unique_donor hn h9 hr mem5 r3 (by decide) hodd ho)
  have badFactor {w : ℕ} (hw : w ∣ 2*n) (h2 : ¬ 2 ∣ w) (h5 : ¬ 5 ∣ w)
      (h3 : w%3=2) : False := by
    obtain ⟨r,pr,rd,r3⟩ := exists_prime_mod3 w h3
    have r2 : r ≠ 2 := fun eq => h2 (eq ▸ rd)
    have r5 : r ≠ 5 := fun eq => h5 (eq ▸ rd)
    exact bad (in_support hn pr r2 (rd.trans hw)) r2 r5 r3
  intro d hd hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with '''+' | '.join(['rfl']*len(rows))+'\n'
for d,path in rows.items():
 r=path[0]
 s+=f'  · have modHit := seed_dvd (r := {r}) (d := {d}) (by reduce_mod_char)\n'
 if len(path)==1:
  s+=f'''    obtain ⟨j,hj⟩ := hit
    have oj := (Nat.odd_mul.mp (hj ▸ ho : Odd ({d}*j))).2
    have lift : 5^{d}+1 ∣ 5^n.factorization 5+1 := by
      rw [hj,pow_mul]; exact odd_shift_dvd _ oj
    exact badFactor (modHit.trans (lift.trans (component_shift hn mem5))) (by decide) (by decide) (by decide)
'''
 else:
  s+=f'    have p0 := seed hit (by decide +kernel : Nat.Prime {r}) (by decide) modHit\n'
  for j,q in enumerate(path[1:]):
   s+=f'    have p{j+1} := step p{j} (by decide) (by decide) (by decide +kernel : Nat.Prime {q}) (by decide) (by decide)\n'
  s+=f'    exact bad p{len(path)-1} (by decide) (by decide) (by decide)\n'
s+='\nend Erdos1052.RepeatedFive\n'
(root/'RepeatedFive.lean').write_text(s)
print(len(rows),'independently checked successor certificates')
