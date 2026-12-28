import AGeneralDigit
import BSquareNecessity
import UniversalProduct
open Set MeasureTheory Topology TopologicalSpace UniversalFuglede AIndependent.Fug AIndependent.Fug.Analysis Finset
open scoped BigOperators ComplexConjugate
namespace BReverse
noncomputable section
variable {G V D:Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
 [CompactSpace G] [T2Space G] [PseudoMetrizableSpace G] [SecondCountableTopology G] [AddCommGroup V]
 [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [LocallyCompactSpace V]
 [MeasurableSpace V] [BorelSpace V] [AddCommGroup D]

variable {J:Type} [Fintype J] [Nonempty J] [Fintype D]
theorem real_finite_orthobasis_lift (f:G→+V) (hf:IsOpenEmbedding f) (r:G→+D)
 (op:∀X:Set D,IsOpen (r ⁻¹' X)) (on:Function.Surjective r)
 (sep:∀x y:G,x≠y→ ∃ c:Char G,c.val x≠c.val y)
 (A:Finset D) (ha:A.Nonempty) (φ:J→AddChar D ℂ)
 (norm:∀ j x,‖φ j x‖=1) (hc:Fintype.card J=A.card)
 (gram:∀ j k:J,j≠k→ ∑ x∈A,φ k x*conj (φ j x)=0) :
 IsL2Spectral V (normalizedRestriction Measure.addHaar (f '' (r ⁻¹' (A:Set _)))) := by
 classical
 letI : MeasurableSpace G:=borel _
 letI : BorelSpace G:=⟨rfl⟩
 let S:=r ⁻¹' (↑A:Set _); let T:=f '' S
 let ρ:Measure V:=Measure.addHaar
 obtain ⟨_,_,_,nz,ft⟩:=general_regular f hf r op on (↑A:Set D) (Finset.coe_nonempty.mpr ha)
 have fK:IsCompact (Set.range f) := isCompact_range hf.continuous
 let Pμ:=((ρ T).toNNReal)⁻¹ • ρ
 let Gμ:=Pμ.comap f
 let ν:=Gμ.restrict S
 letI : Gμ.IsAddLeftInvariant := comap_invariant f hf Pμ
 letI : IsFiniteMeasure Gμ := ⟨by
   change (Pμ.comap f) Set.univ<⊤
   rw [hf.measurableEmbedding.comap_apply,Set.image_univ]
   exact fK.measure_lt_top⟩
 letI : IsProbabilityMeasure ν := ⟨by
   rw [Measure.restrict_apply_univ];change Pμ.comap f S=1
   rw [hf.measurableEmbedding.comap_apply]
   change ↑(((ρ T).toNNReal)⁻¹) * ρ T=1
   rw [ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.mpr ⟨nz.ne',ft.ne⟩),ENNReal.coe_toNNReal ft.ne]; exact ENNReal.inv_mul_cancel nz.ne' ft.ne⟩
 letI : (Gμ.restrict S).WeaklyRegular := Measure.WeaklyRegular.restrict_of_measure_ne_top (measure_ne_top Gμ S)
 letI : MeasurableSpace D := ⊤
 letI : MeasurableSingletonClass D := ⟨fun _=>trivial⟩
 have hm : Measurable r := fun X _ => (op X).measurableSet
 choose pick hp using actual_char_extension r.ker (op {0})
 let eval (j:J) (a:A) : ℂ := φ j a.val
 have ie (j k:J): (∑ a:A,eval j a*conj (eval k a))=if j=k then (A.card:ℂ) else 0 := by
   split_ifs with h
   · subst j
     have v (a:A) : eval k a * conj (eval k a)=1 := by rw [RCLike.mul_conj,norm k a.val];norm_num
     simp [v]
   · exact (Finset.sum_coe_sort A (fun a=>φ j a*conj (φ k a))).trans (gram k j (Ne.symm h))
 obtain ⟨bb,hbb⟩:=complete_basis eval (fun j x=>conj (eval j x)) (A.card:ℂ) (by exact_mod_cast Finset.card_ne_zero.mpr ha) (hc.trans (Fintype.card_coe _).symm) ie
 let ψ (j:J):Char G := ⟨⟨fun x => φ j (r x),continuous_def.mpr fun S _ => op ((φ j) ⁻¹' S)⟩,
   fun x y=>by change φ j (r (x+y)) = φ j (r x)*φ j (r y);rw [map_add,AddChar.map_add_eq_mul], fun x=>norm j (r x)⟩
 obtain ⟨b,hb⟩:=finite_to_l2_basis r hm on A Gμ sep pick
   (fun τ=>Subtype.ext (ContinuousMap.ext (hp τ))) bb ψ (fun i=>φ i) (fun _ _=>rfl)
   (fun j x=>congrFun (congrFun hbb j) x) (fun i=>(φ i).map_zero_eq_one) gram
   (fun _ _=> integrableOn_univ.mp (IntegrableOn.of_finite (Set.toFinite _)))
 let χ:=fun tj:Char r.ker × J => times (pick tj.1) (ψ tj.2)
 choose γ hγ using fun i => along_embedding f hf (χ i)
 obtain ⟨b',eb⟩:= lift_basis_by_map f hf.measurableEmbedding.measurable ν b χ (fun j => congrFun hb j) γ hγ
 have E : Measure.map f ν=normalizedRestriction ρ T := map_back f hf Pμ S
 change IsL2Spectral V (normalizedRestriction ρ T)
 rw [←E]
 exact ⟨_,γ,b',fun i => (eb i) ▸ BoundedContinuousFunction.coeFn_toLp 2 _ ℂ (bounded (γ i))⟩
#print axioms real_finite_orthobasis_lift
end
end BReverse
