import BFirstGram
open Set MeasureTheory UniversalFuglede AIndependent.Fug.Analysis Finset
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
namespace BReverse
variable {G J Y:Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
 [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Y]
variable (p m:ℕ) [Fact p.Prime]
local instance : NeZero p:=⟨(Fact.out:Nat.Prime p).ne_zero⟩
local notation "Z" => ZMod (p^m)
theorem measure_factor_frequencies (r:G→+Z) (op:∀ S:Set Z,IsOpen (r ⁻¹' S)) (on:Function.Surjective r)
 (A:Finset Z) (ha:A.Nonempty) (μ:Measure G) [μ.IsAddLeftInvariant] [IsFiniteMeasure μ]
 [IsProbabilityMeasure (restricted r A μ)] (ν:Measure Y) [IsFiniteMeasure ν]
 (b:HilbertBasis J ℂ (Lp ℂ 2 ((restricted r A μ).prod ν)))
 (φ:J→Char G) (w:J→Lp ℂ 2 ν) (hb:∀j,b j=tensor (toL2 _ (φ j)) (w j))
 (wn:∀ j,‖w j‖=1) (unit:∃y:Lp ℂ 2 ν,‖y‖=1) :
 (∃ C:Finset Z, PairedSpectrum (complexCharacter (p^m)) cyclicPair A C) ∧
 (∃ (I:Type) (pick:I→J) (bb:HilbertBasis I ℂ (Lp ℂ 2 ν)),∀ i,bb i=w (pick i)) := by
 classical
 letI : MeasurableSpace Z:=⊤
 letI : MeasurableSingletonClass Z:=⟨fun _=>trivial⟩
 have h:Measurable r:=fun X _=>(op X).measurableSet
 let S:Type:={j:J // zeroSec r (φ j)}
 let char (i:S):=down r on (φ i.val) i.property
 choose u hu using fun i:S=>chartOnto (cyclic_sep p m) (char i)
 obtain ⟨C,col,hcol,ns,oc⟩:=cyclic_ortho_coloring p m (complexCharacter (p^m)) A
 let color (i:S):C:=⟨col (u i),hcol _⟩
 let I (c:C):Type:={i:S // color i=c}
 let v (c:C) (i:I c):=w i.val.val
 have orth (c:C):Orthonormal ℂ (v c) := by
   constructor
   · exact fun i=>wn i.val.val
   · intro i j ne
     have nij:i.val.val≠j.val.val:=fun e=>ne (Subtype.ext (Subtype.ext e))
     have z:=b.orthonormal.inner_eq_zero nij
     simp only [hb,tensor_inner] at z
     rw [firstInner r h on A μ _ _ i.val.prop j.val.prop] at z
     have mass:(μ.real (r ⁻¹' {0}):ℂ)≠0 := by intro z;have e:=massEq r h on A μ 0;rw [z,zero_mul] at e;exact zero_ne_one e
     have e (k:S) (a:Z): chart cyclicPair (u k) a = char k a :=
       congrArg (fun g:AddChar Z ℂ => g a) (hu k)
     have gn : (∑ a∈A,char j.val a*conj (char i.val a))≠0 := by
       simp_rw [←e,chartDiff (cyclic_sym p m)]
       change pairedSum (complexCharacter (p^m)) cyclicPair A (u j.val-u i.val)≠0
       rw [cyclic_paired_sum]
       by_cases ij:u j.val=u i.val
       · rw [ij,sub_self];exact cyclic_char_nonempty_zero p m _ A ha
       · exact ns _ _ ij (congrArg Subtype.val (j.property.trans i.property.symm))
     exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero mass gn)
 have csize:Fintype.card (↑C)≤A.card:=by simpa using paired_ortho_card (complexCharacter (p^m)) cyclicPair A C ha oc
 have sat (y:Lp ℂ 2 ν) : (∑ c:C, ∑' i:I c,‖⟪v c i,y⟫_ℂ‖^2)=(A.card:ℝ)*‖y‖^2 := by
   by_cases yz:y=0
   · subst y;simp
   have mass:=one_cell_product_parseval r h op on A ha μ ν b φ w hb y
   let pow (i:S):ℝ:=‖⟪w i.val,y⟫_ℂ‖^2
   have su:Summable pow := by
     by_contra ns
     have nz: (A.card:ℝ)*‖y‖^2≠0 := mul_ne_zero (by exact_mod_cast Finset.card_ne_zero.mpr ha) (pow_ne_zero _ (norm_ne_zero_iff.mpr yz))
     exact nz (mass.symm.trans (tsum_eq_zero_of_not_summable ns))
   have g := (su.hasSum.tsum_fiberwise color).tsum_eq
   rw [tsum_fintype] at g
   exact g.trans mass
 obtain ⟨ce,all⟩:=bessel_saturation I v A.card csize orth unit sat
 have es:C.card=A.card:=by simpa using ce
 have nc:C.Nonempty:=Finset.card_pos.mp (es.symm ▸ Finset.card_pos.mpr ha)
 let c:C:=⟨_,nc.choose_spec⟩
 obtain ⟨bb,eb⟩:=all c
 exact ⟨⟨C,es.symm,oc⟩,⟨I c,fun i=>i.val.val,bb,fun i=>congrFun eb i⟩⟩
#print axioms measure_factor_frequencies
end BReverse
