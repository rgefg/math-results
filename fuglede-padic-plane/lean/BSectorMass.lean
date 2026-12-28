import BProductL2
open Set MeasureTheory Topology UniversalFuglede AIndependent.Fug AIndependent.Fug.Analysis Finset
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
namespace BReverse
theorem real_parseval {J H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b:HilbertBasis J ℂ H) (x:H) :
 (∑' j:J,‖⟪b j,x⟫_ℂ‖ ^ 2)=‖x‖^2 := by
 have h := lp.norm_rpow_eq_tsum (E:=fun _:J=>ℂ) (p:=2) (by norm_num) (b.repr x)
 simpa [b.repr_apply_apply] using h.symm
variable {G D J Y:Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
 [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [AddCommGroup D] [MeasurableSpace D] [MeasurableSingletonClass D] [MeasurableSpace Y]
theorem one_cell_product_parseval (r:G→+D) (h:Measurable r) (op:∀ S:Set D,IsOpen (r ⁻¹' S))
 (on:Function.Surjective r) (A:Finset D) (ha:A.Nonempty) (μ:Measure G)
 [μ.IsAddLeftInvariant] [IsFiniteMeasure μ] [IsProbabilityMeasure (restricted r A μ)]
 (ν:Measure Y) [IsFiniteMeasure ν] (b:HilbertBasis J ℂ (Lp ℂ 2 ((restricted r A μ).prod ν)))
 (φ:J→Char G) (w:J→Lp ℂ 2 ν) (hb:∀j,b j=tensor (toL2 _ (φ j)) (w j)) (y:Lp ℂ 2 ν) :
 (∑' j:{j:J // zeroSec r (φ j)},‖⟪w j.val,y⟫_ℂ‖^2)=(A.card:ℝ)*‖y‖^2 := by
 classical
 obtain ⟨a,aa⟩:=ha
 obtain ⟨t,et⟩:=on a
 let S:Set J:={j|zeroSec r (φ j)}
 let R:=restricted r A μ
 let δ:=ContinuousMap.toLp 2 R ℂ (delta r op a)
 let m:ℝ:=μ.real (r ⁻¹' {a})
 have size:m*(A.card:ℝ)=1:=by exact_mod_cast massEq r h on A μ a
 have pos : m≠0:=by intro n;rw [n,zero_mul] at size;exact zero_ne_one size
 have mpos:0≤m:=measureReal_nonneg
 have self:‖tensor δ y‖^2=m*‖y‖^2 := by
   have g:=tensor_inner δ δ y y
   rw [innerDeltaSelf r op μ A a aa,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at g
   apply Complex.ofReal_injective;push_cast;exact g
 have coeff (j:J) : ‖⟪b j,tensor δ y⟫_ℂ‖^2 =
   S.indicator (fun i:J=>m^2*‖⟪w i,y⟫_ℂ‖^2) j := by
   rw [hb,tensor_inner,norm_mul,mul_pow,norm_inner_symm,innerDelta r op μ A a aa]
   change ‖∫ x in r ⁻¹' {a}, (φ j).val x ∂μ‖^2 * _ = _
   by_cases z:zeroSec r (φ j)
   · rw [onSector r op μ a t et (φ j) z,Set.indicator_of_mem (show j∈S from z)]
     simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg,(φ j).prop.2,mul_one];rfl
   · rw [offSector r μ a (φ j) z,Set.indicator_of_not_mem (show j∉S from z)];simp
 have p:=real_parseval b (tensor δ y)
 simp_rw [coeff] at p
 rw [←_root_.tsum_subtype,tsum_mul_left,self] at p
 change m^2 * (∑' j:{j:J // zeroSec r (φ j)},‖⟪w j.val,y⟫_ℂ‖^2)=m*‖y‖^2 at p
 apply mul_left_cancel₀ pos
 calc m*_=m⁻¹*(m^2 * (∑' j:{j:J // zeroSec r (φ j)},‖⟪w j.val,y⟫_ℂ‖^2)) := by field_simp;ring
      _ = ‖y‖^2 := by rw [p];field_simp
      _ = m*((A.card:ℝ)*‖y‖^2) := by rw [←mul_assoc,size,one_mul]
#print axioms one_cell_product_parseval
end BReverse
