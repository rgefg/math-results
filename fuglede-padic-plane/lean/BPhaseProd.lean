import BPairPositive
open Set MeasureTheory UniversalFuglede Finset
open scoped BigOperators
noncomputable section
namespace BReverse
variable (p m d:ℕ) [Fact p.Prime]
local instance : NeZero p:=⟨(Fact.out:Nat.Prime p).ne_zero⟩
local notation "Z" => ZMod (p^m)
local notation "F" => Fin d→Z
theorem cyclic_sym (x y:Z) : cyclicPair x y=cyclicPair y x := mul_comm _ _
theorem cyclic_sep (j k:Z) (h:∀x:Z,cyclicPair j x=cyclicPair k x) : j=k := by simpa [cyclicPair] using h 1
theorem vec_sym (x y:F) : vectorPair p m d x y=vectorPair p m d y x := by simp [vectorPair,mul_comm]
theorem vec_sep (j k:F) (h:∀x:F,vectorPair p m d j x=vectorPair p m d k x) : j=k := by
 classical
 funext i
 have v (x:F) : vectorPair p m d x (Pi.single i 1) = x i := by
    change (∑ l:Fin d,x l * (Pi.single i 1 : F) l)=x i
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ ne;simp [Pi.single_eq_of_ne ne]
    · simp
 simpa only [v] using h (Pi.single i 1)
theorem pv_sym (x y:Z×F) :
 productPair (vectorPair p m d) x y=productPair (vectorPair p m d) y x := by
 change x.1*y.1+_ = y.1*x.1+_;rw [mul_comm x.1,vec_sym p m d x.2 y.2]
theorem pv_sep (j k:Z×F) (h:∀x, productPair (vectorPair p m d) j x=productPair (vectorPair p m d) k x): j=k := by
 apply Prod.ext
 · have hh:=h (1,0)
   change j.1*1+vectorPair p m d j.2 0=k.1*1+vectorPair p m d k.2 0 at hh
   simpa using hh
 · apply vec_sep p m d;intro x;have hh:=h (0,x)
   change j.1*0+vectorPair p m d j.2 x=k.1*0+vectorPair p m d k.2 x at hh
   simpa using hh
theorem finite_prod_suff (A C:Finset Z) (B D:Finset F)
 (a:PairedSpectrum (complexCharacter (p^m)) cyclicPair A C)
 (b:PairedSpectrum (complexCharacter (p^m)) (vectorPair p m d) B D) :
 PairedSpectrum (complexCharacter (p^m)) (productPair (vectorPair p m d)) (A.product B) (C.product D) := by
 constructor
 · exact (Finset.card_product A B).trans ((congrArg₂ (·*·) a.1 b.1).trans (Finset.card_product C D).symm)
 · intro x hx y hy ne
   rw [product_factor];by_cases h:x.1=y.1
   · have e:x.2≠y.2:=fun z=>ne (Prod.ext h z)
     rw [show (x-y).2=x.2-y.2 by rfl,b.2 _ (Finset.mem_product.mp hx).2 _ (Finset.mem_product.mp hy).2 e,mul_zero]
   · have v:=a.2 _ (Finset.mem_product.mp hx).1 _ (Finset.mem_product.mp hy).1 h
     rw [cyclic_paired_sum] at v
     rw [show (x-y).1=x.1-y.1 by rfl,v,zero_mul]
#print axioms finite_prod_suff
end BReverse
