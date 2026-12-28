import ADigitNormal
open Set MeasureTheory Topology Function Metric
namespace AIndependent.Fug.Analysis
noncomputable section
variable (p:ℕ) [Fact p.Prime] (d:ℕ)
local notation "I" => ℤ_[p]
local notation "P" => ℚ_[p]
def scalarEmbed (c:P) : (Fin d→I) →+ (Fin d→ P) where
 toFun x i := c * (x i:P)
 map_zero' := by ext; exact mul_zero _
 map_add' _ _ :=by ext;exact mul_add _ _ _
theorem scalarEmbed_open (c:P) (hc:c≠0) : IsOpenEmbedding (scalarEmbed p d c) := by
 have E:IsOpenEmbedding (fun x : Fin d→P => fun i=> c*x i) := by
   apply IsOpenEmbedding.of_continuous_injective_isOpenMap
   · exact continuous_pi (fun i=>continuous_const.mul (continuous_apply i))
   · intro x y h;funext i;exact mul_left_cancel₀ hc (congrFun h i)
   · change IsOpenMap (Pi.map (fun _:Fin d=>fun (z:P)=>c*z))
     apply IsOpenMap.piMap (fun _ => (Homeomorph.mulLeft₀ c hc).isOpenMap)
     simp
 exact E.comp (coord_embedding p d)
theorem bounded_in_scale (T:Set (Fin d→P)) (K:IsCompact T) :
 ∃ c:P,c≠0 ∧ T⊆Set.range (scalarEmbed p d c) := by
 classical
 obtain ⟨M,hM⟩:=K.isBounded.subset_closedBall (0:Fin d→P)
 have hp:(1:ℝ)<p := by exact_mod_cast (Fact.out:Nat.Prime p).one_lt
 obtain ⟨m,hm⟩:=pow_unbounded_of_one_lt M hp
 let a:P:=(p:P)^m
 have nz:a≠0:=pow_ne_zero _ (by exact_mod_cast (Fact.out:Nat.Prime p).ne_zero)
 refine ⟨a⁻¹,inv_ne_zero nz,?_⟩
 intro x hx
 have v: ∀ i,‖x i‖≤(p:ℝ)^m:=by
   intro i
   have z:=dist_le_pi_dist x (0:Fin d→P) i
   simp only [Pi.zero_apply,dist_zero_right] at z
   exact (z.trans (by simpa [Metric.mem_closedBall,dist_zero_right] using hM hx)).trans hm.le
 have na:‖a‖=((p:ℝ)^m)⁻¹ := by simp [a,norm_pow,inv_pow]
 have unit : ∀ i,‖a * x i‖≤1:=by
   intro i;rw [norm_mul,na]
   exact (inv_mul_le_one₀ (pow_pos (zero_lt_one.trans hp) m)).mpr (v i)
 refine ⟨fun i=>⟨a*x i,unit i⟩,?_⟩
 funext i;change a⁻¹*(a*x i)=x i;rw [←mul_assoc,inv_mul_cancel₀ nz,one_mul]
theorem compact_open_normal (T:Set (Fin d→P)) (K:IsCompact T) (O:IsOpen T) :
 ∃ c:P,c≠0 ∧ ∃ n:ℕ,∀ m≥n,∃ A:Finset (Fin d→ZMod (p^m)),
 T=scalarEmbed p d c '' ((allDigits p d m) ⁻¹' (↑A:Set _)) := by
 obtain ⟨c,nz,inc⟩:=bounded_in_scale p d T K
 let f:=scalarEmbed p d c
 have E:=scalarEmbed_open p d c nz
 let S:=f ⁻¹' T
 have C:IsCompact S:=(K.isClosed.preimage E.continuous).isCompact
 have O':IsOpen S:=O.preimage E.continuous
 obtain ⟨n,hn⟩:=compact_digits p d S C O'
 refine ⟨c,nz,n,fun m hm=>?_⟩
 obtain ⟨A,eq⟩:=hn m hm
 exact ⟨A,by rw [←eq];exact (Set.image_preimage_eq_of_subset inc).symm⟩
#print axioms compact_open_normal
#check compact_open_normal
end
end AIndependent.Fug.Analysis
