import UniversalCyclotomic
open scoped BigOperators
namespace UniversalFuglede
variable {K:Type*} [Field K] [CharZero K]

theorem count_root_balance_gen (p d n:ℕ) (hp:p.Prime) (hn:n=p^(d+1)) [NeZero n]
    (c:ZMod n→ℕ) (χ:PrimChar n K)
    (hs:∑ t:ZMod n,(c t:K)*χ.eval t=0)
    (t u:ZMod n) (he:t.val%(p^d)=u.val%(p^d)) : c t=c u := by
  subst n
  exact count_root_balance p d hp c χ hs t u he

variable (p L:ℕ) [Fact p.Prime] [NeZero L]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

theorem charSumG_counts_TS (χ:PrimChar (p^4*L) K) (A:Finset (G p L)) (f:G p L) :
    charSumG p L χ A f=∑ t:ZG p L,(countG p L A f t:K)*χ.eval t := by
  classical
  unfold charSumG
  rw [← Finset.sum_fiberwise_of_maps_to' (t:=Finset.univ)
    (g:=fun x => phaseG p L x f) (fun _ _ => Finset.mem_univ _) χ.eval]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_const,nsmul_eq_mul,countG]

theorem upperG_val_mod (d:ℕ) (hL:L=p^d) (t:ZG p L) (k:P p) :
    (t+upperG p L k).val%(p^(d+3))=t.val%(p^(d+3)) := by
  rw [upperG_pow p L d hL k]
  have H : p^(d+3)∣p^4*L := by
    rw [hL,← pow_add]
    exact pow_dvd_pow _ (by omega)
  let a : ZG p L→+* ZMod (p^(d+3)) := ZMod.castHom H _
  have hzero:a ((p:ZG p L)^(d+3)*(k.val:ZG p L))=0 := by
    rw [map_mul,map_pow,map_natCast,← Nat.cast_pow,ZMod.natCast_self,zero_mul]
  have hEq:a (t+(p:ZG p L)^(d+3)*(k.val:ZG p L))=a t := by rw [map_add,hzero,add_zero]
  have hh:=congrArg ZMod.val hEq
  unfold a at hh
  simp only [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast] at hh
  exact hh

theorem char_zero_cycloG (d:ℕ) (hL:L=p^d) (χ:PrimChar (p^4*L) K)
    (A:Finset (G p L)) (f:G p L) (h:charSumG p L χ A f=0) :
    CycloZeroG p L A f := by
  rw [charSumG_counts_TS] at h
  intro t k
  have H:p^4*L=p^((d+3)+1) := by
    calc
      _ = p^(4+d) := by rw [hL,pow_add]
      _ = _ := congrArg (fun n:ℕ=>p^n) (by omega)
  exact count_root_balance_gen p (d+3) _ (Fact.out:p.Prime) H (countG p L A f) χ h
    t (t+upperG p L k) (upperG_val_mod p L d hL t k).symm

/-- A genuine finite rank-two p-group counterexample to tile ⇒ spectral,
for every prime p, over every characteristic-zero field with primitive
character. Neither the tiling nor absence of spectrum is a hypothesis. -/
theorem universal_ranktwo_TS_char :
    ∃ A C:Finset (G p (p^15)), A.card=p^15*p^4 ∧ A.Nonempty ∧
      TilePairG p (p^15) A C ∧
      ∀ (K:Type) [Field K] [CharZero K] (χ:PrimChar (p^4*p^15) K)
        (B:Finset (G p (p^15))), ¬CharSpectrumG p (p^15) χ A B := by
  obtain ⟨A,C,ha,ht,hn⟩:=universal_ranktwo_TS_count p
  refine ⟨A,C,ha,?_,ht,?_⟩
  · apply Finset.card_pos.mp;rw [ha]
    exact Nat.mul_pos (pow_pos (Fact.out:p.Prime).pos _) (pow_pos (Fact.out:p.Prime).pos _)
  · intro K _ _ χ B hb
    apply hn
    refine ⟨B,hb.1,?_⟩
    intro x hx y hy hxy
    exact char_zero_cycloG p (p^15) 15 rfl χ A _ (hb.2 x hx y hy hxy)

/-- True complex Fourier non-spectrality. No unproved cyclotomic criterion. -/
theorem universal_ranktwo_TS_complex :
    ∃ A C:Finset (G p (p^15)), A.card=p^15*p^4 ∧ A.Nonempty ∧
      STTilePairG p (p^15) A C ∧
      ∀ B:Finset (G p (p^15)), ¬CharSpectrumG p (p^15) (complexCharacter (p^4*p^15)) A B := by
  obtain ⟨A,C,ha,hn,ht,hs⟩:=universal_ranktwo_TS_char p
  exact ⟨A,C,ha,hn,ht,hs ℂ (complexCharacter (p^4*p^15))⟩

#print axioms char_zero_cycloG
#print axioms universal_ranktwo_TS_char
#print axioms universal_ranktwo_TS_complex
end UniversalFuglede
