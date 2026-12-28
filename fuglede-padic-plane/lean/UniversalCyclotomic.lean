import UniversalSTComplex
import UniversalTS
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

open scoped BigOperators
open Polynomial
namespace UniversalFuglede
variable {K:Type*} [Field K] [CharZero K]

theorem PrimChar.pow_nat {n:ℕ} [NeZero n] (χ:PrimChar n K) (m:ℕ) :
    χ.eval 1 ^ m = χ.eval (m:ZMod n) := by
  induction m with
  | zero => simp [χ.map_zero]
  | succ m ih => rw [pow_succ,ih,Nat.cast_succ,χ.map_add]

theorem PrimChar.primitive {n:ℕ} [NeZero n] (χ:PrimChar n K) : IsPrimitiveRoot (χ.eval 1) n := by
  constructor
  · rw [χ.pow_nat,ZMod.natCast_self,χ.map_zero]
  · intro m hm
    have H := χ.injective ((χ.pow_nat m).symm.trans (hm.trans χ.map_zero.symm))
    have h := congrArg (ZMod.val) H
    rw [ZMod.val_natCast,ZMod.val_zero] at h
    exact Nat.dvd_iff_mod_eq_zero.mpr h

noncomputable def countPoly (n:ℕ) [NeZero n] (c:ZMod n→ℕ) : ℚ[X] :=
    ∑ t:ZMod n,monomial t.val (c t:ℚ)

theorem countPoly_coeff (n:ℕ) [NeZero n] (c:ZMod n→ℕ) (t:ZMod n) :
    (countPoly n c).coeff t.val=c t := by
  classical
  unfold countPoly
  rw [Polynomial.finset_sum_coeff,Finset.sum_eq_single t]
  · simp
  · intro u _ hu
    rw [Polynomial.coeff_monomial,if_neg (fun he=>hu (ZMod.val_injective n he))]
  · simp

theorem countPoly_degree (n:ℕ) [NeZero n] (c:ZMod n→ℕ) :
    (countPoly n c).natDegree<n := by
  have hp:0<n:=NeZero.pos n
  have h:(countPoly n c).natDegree≤n-1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    unfold countPoly
    rw [Polynomial.finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro t _
    rw [Polynomial.coeff_monomial,if_neg (by have ht:=ZMod.val_lt t;omega)]
  omega

theorem countPoly_aeval (n:ℕ) [NeZero n] (c:ZMod n→ℕ) (χ:PrimChar n K) :
    aeval (χ.eval 1) (countPoly n c) = ∑ t:ZMod n,(c t:K)*χ.eval t := by
  classical
  unfold countPoly
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [aeval_monomial,χ.pow_nat,ZMod.natCast_zmod_val]
  norm_cast

/-- For a prime power modulus, a rational polynomial of degree below
the modulus which vanishes on a primitive root has coefficients constant
on each residue class modulo the preceding prime power. -/
theorem cyclotomic_coeff_mod (p d:ℕ) (hp:p.Prime) (Q:ℚ[X]) (hQ:Q.natDegree<p^d)
    (m:ℕ) (hm:m<p^(d+1)) :
    (Q * cyclotomic (p^(d+1)) ℚ).coeff m = Q.coeff (m%(p^d)) := by
  have hq:0<p^d := pow_pos hp.pos _
  have hi:m/p^d<p := (Nat.div_lt_iff_lt_mul hq).2 (by simpa [pow_succ,mul_comm] using hm)
  rw [cyclotomic_prime_pow_eq_geom_sum hp,Finset.mul_sum,Polynomial.finset_sum_coeff]
  simp_rw [← pow_mul,Polynomial.coeff_mul_X_pow']
  rw [Finset.sum_eq_single (m/p^d)]
  · rw [if_pos (Nat.mul_div_le m (p^d)),← Nat.mod_eq_sub_mul_div]
  · intro j hj hji
    by_cases h:p^d*j≤m
    · rw [if_pos h]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hle:j≤m/p^d := (Nat.le_div_iff_mul_le hq).2 (by simpa [mul_comm] using h)
      have hlt:j<m/p^d := lt_of_le_of_ne hle hji
      have H1:=Nat.mul_le_mul_left (p^d) (show j+1≤m/p^d by omega)
      rw [Nat.mul_succ] at H1
      have H2 : p^d*j+p^d≤m := le_trans H1 (Nat.mul_div_le m (p^d))
      omega
    · rw [if_neg h]
  · intro H
    exact False.elim (H (Finset.mem_range.mpr hi))

theorem count_root_balance (p d:ℕ) (hp:p.Prime) [NeZero (p^(d+1))]
    (c:ZMod (p^(d+1))→ℕ) (χ:PrimChar (p^(d+1)) K)
    (hs:∑ t:ZMod (p^(d+1)),(c t:K)*χ.eval t=0)
    (t u:ZMod (p^(d+1))) (he:t.val%(p^d)=u.val%(p^d)) :
    c t=c u := by
  classical
  let P:=countPoly (p^(d+1)) c
  have hP:aeval (χ.eval 1) P=0 := by rw [countPoly_aeval,hs]
  have H:=minpoly.dvd ℚ (χ.eval 1) hP
  rw [← cyclotomic_eq_minpoly_rat χ.primitive (pow_pos hp.pos _)] at H
  obtain ⟨Q,hQ⟩:=H
  by_cases h0:Q=0
  · have ht:=countPoly_coeff (p^(d+1)) c t
    have hu:=countPoly_coeff (p^(d+1)) c u
    change P.coeff t.val=_ at ht
    change P.coeff u.val=_ at hu
    rw [hQ,h0,mul_zero,coeff_zero] at ht hu
    exact_mod_cast (ht.symm.trans hu)
  have hdeg := countPoly_degree (p^(d+1)) c
  change P.natDegree<_ at hdeg
  rw [hQ,natDegree_mul (cyclotomic_ne_zero _ ℚ) h0,natDegree_cyclotomic,Nat.totient_prime_pow hp (by omega)] at hdeg
  have hqd:Q.natDegree<p^d := by
    rw [show d+1-1=d by omega,pow_succ] at hdeg
    have H0 : p^d*(p-1)+p^d=p^d*p := by
      calc
        _ = p^d*(p-1+1) := by rw [Nat.mul_add,Nat.mul_one]
        _ = _ := by have hh:=hp.pos;congr;omega
    omega
  have ht:=countPoly_coeff (p^(d+1)) c t
  have hu:=countPoly_coeff (p^(d+1)) c u
  change P.coeff t.val=_ at ht
  change P.coeff u.val=_ at hu
  rw [hQ,mul_comm,cyclotomic_coeff_mod p d hp Q hqd t.val (ZMod.val_lt t)] at ht
  rw [hQ,mul_comm,cyclotomic_coeff_mod p d hp Q hqd u.val (ZMod.val_lt u)] at hu
  rw [he] at ht
  exact_mod_cast (ht.symm.trans hu)

#print axioms count_root_balance
end UniversalFuglede
