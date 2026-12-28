import AHighCoordinates
open Set MeasureTheory Topology Function Metric
namespace AIndependent.Fug.Analysis
noncomputable section
variable (p:ℕ) [Fact p.Prime] (d:ℕ)
local notation "I" => ℤ_[p]
local notation "P" => ℚ_[p]
def allDigits (n:ℕ) : (Fin d→I) →+ (Fin d→ZMod (p^n)) where
 toFun x i:=PadicInt.toZModPow n (x i)
 map_zero' :=by ext i;exact map_zero _
 map_add' x y:=by ext i;exact map_add _ _ _
theorem allDigits_on (n:ℕ) : Surjective (allDigits p d n) := by
 intro y
 choose x hx using fun i=>reduction_onto p n (y i)
 exact ⟨x,funext hx⟩
private lemma digit_dist (n:ℕ) (x y:I) :
 PadicInt.toZModPow n x=PadicInt.toZModPow n y ↔ dist x y≤ (p:ℝ)^(-(n:ℤ)) := by
 rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero]
theorem allDigits_open (n:ℕ) (A:Set (Fin d→ZMod (p^n))) : IsOpen ((allDigits p d n) ⁻¹' A) := by
 apply Metric.isOpen_iff.mpr;intro x hx
 have pp:(0:ℝ)<p:=by exact_mod_cast (Fact.out:Nat.Prime p).pos
 refine ⟨(p:ℝ)^(-(n:ℤ)),zpow_pos pp _,?_⟩
 intro y hy; change allDigits p d n y∈A
 have hxy:allDigits p d n y=allDigits p d n x:=funext fun i=> (digit_dist p n _ _).mpr (((dist_le_pi_dist y x i).trans_lt hy).le)
 rw [hxy];exact hx
theorem compact_digits (S:Set (Fin d→I)) (hc:IsCompact S) (ho:IsOpen S) :
 ∃ n:ℕ,∀ m≥n, ∃ A:Finset (Fin d→ZMod (p^m)), S=(allDigits p d m) ⁻¹' (↑A:Set _) := by
 classical
 obtain ⟨δ,hδ,lebes⟩:=lebesgue_number_lemma_of_metric (c:=fun _:Unit=>S) hc (fun _=>ho) (fun x hx=>Set.mem_iUnion.mpr ⟨(),hx⟩)
 obtain ⟨n,hn⟩:=PadicInt.exists_pow_neg_lt p hδ
 have pp:1≤(p:ℝ):=by exact_mod_cast (Fact.out:Nat.Prime p).one_le
 refine ⟨n,fun m hm=>?_⟩
 let r:=allDigits p d m
 let A:Set (Fin d→ZMod (p^m)):=r '' S
 refine ⟨A.toFinset,?_⟩;rw [Set.coe_toFinset]
 apply Set.Subset.antisymm (Set.subset_preimage_image r S)
 intro y; rintro ⟨x,hx,ex⟩
 obtain ⟨_,ballinc⟩:=lebes x hx
 apply ballinc
 apply lt_of_le_of_lt _ hn
 apply le_trans _ (zpow_le_zpow_right₀ pp (show -(m:ℤ)≤-(n:ℤ) by exact neg_le_neg (by exact_mod_cast hm)))
 apply (dist_pi_le_iff (zpow_nonneg (zero_le_one.trans pp) _)).mpr
 intro i
 exact (digit_dist p m _ _).mp (congrFun ex.symm i)
#print axioms compact_digits
end
end AIndependent.Fug.Analysis
