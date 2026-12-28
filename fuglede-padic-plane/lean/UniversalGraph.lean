import UniversalCarry
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel

open scoped BigOperators
namespace UniversalFuglede
variable (p : ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

abbrev U := ZMod (p^4)
def redU : U p →+* P p :=
  ZMod.castHom (show p ∣ p^4 by exact dvd_pow_self _ (by decide)) _
def liftU (x : P p) : U p := x.val
def toR : U p →+* R p :=
  ZMod.castHom (show p^2 ∣ p^4 by use p^2; ring) _
def shiftU (c : P p) : U p := (p:U p)^3 * liftU p c
def blockU (b c : P p) : U p := (p:U p)^2 * liftU p b + shiftU p c

theorem redU_lift (x : P p) : redU p (liftU p x) = x := by
  unfold liftU
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem redU_shift (c : P p) : redU p (shiftU p c) = 0 := by
  simp [shiftU,ZMod.natCast_self]

theorem redU_block (b c : P p) : redU p (blockU p b c) = 0 := by
  simp [blockU,redU_shift,ZMod.natCast_self]

theorem toR_shift (c : P p) : toR p (shiftU p c) = 0 := by
  simp [shiftU, pow_succ, p_sq_zero]

theorem toR_block (b c : P p) : toR p (blockU p b c) = 0 := by
  simp [blockU,toR_shift,pow_two,p_sq_zero]

def repU (g : U p → R p) (i r : P p) : U p :=
  liftU p i + shiftU p (r-red p (g (liftU p i)))

theorem repU_red (g : U p → R p) (i r : P p) :
    redU p (repU p g i r) = i := by simp [repU,redU_lift,redU_shift]

theorem repU_gred (g : U p → R p)
    (Hshift : ∀ u c, red p (g (u+shiftU p c)) = red p (g u)+c)
    (i r : P p) : red p (g (repU p g i r)) = r := by
  rw [repU,Hshift]
  abel

/-- An across-class matching rule, or a disjointness rule, forces a
single section of reduction to represent all values within class zero. -/
theorem local_section (g : U p → R p)
    (Hshift : ∀ u c, red p (g (u+shiftU p c)) = red p (g u)+c)
    (Hglobal :
      (∀ u u', redU p u ≠ redU p u' → red p (g u) = red p (g u') → g u = g u') ∨
      (∀ u u', redU p u ≠ redU p u' → g u ≠ g u')) :
    ∃ h : P p → R p, (∀ r, red p (h r) = r) ∧
      (∀ u, redU p u = 0 → g u = h (red p (g u))) := by
  classical
  rcases Hglobal with Hmatch | Hdisj
  · let h : P p → R p := fun r => g (repU p g 1 r)
    refine ⟨h, ?_, ?_⟩
    · intro r
      exact repU_gred p g Hshift 1 r
    · intro u hu
      apply Hmatch
      · rw [hu,repU_red]
        exact zero_ne_one
      · exact (repU_gred p g Hshift 1 (red p (g u))).symm
  · let D : P p × P p → R p := fun x => g (repU p g x.1 x.2)
    have Di : Function.Injective D := by
      intro x y h
      have hi : x.1 = y.1 := by
        by_contra hn
        apply Hdisj (repU p g x.1 x.2) (repU p g y.1 y.2) _ h
        simpa [repU_red] using hn
      have hr := congrArg (red p) h
      have hj : x.2 = y.2 := by
        simpa only [D,repU_gred p g Hshift] using hr
      exact Prod.ext hi hj
    have Ds : Function.Surjective D :=
      ((Fintype.bijective_iff_injective_and_card D).2 ⟨Di,by simp [Fintype.card_prod,ZMod.card,pow_two]⟩).2
    let h (r : P p) := D (0,r)
    refine ⟨h, ?_, ?_⟩
    · intro r
      exact repU_gred p g Hshift 0 r
    · intro u hu
      obtain ⟨⟨i,r⟩,he⟩ := Ds (g u)
      have hi : i=0 := by
        by_contra hn
        apply Hdisj (repU p g i r) u _ he
        simpa [repU_red,hu] using hn
      have hr := congrArg (red p) he
      have hrr : r=red p (g u) := by
        simpa only [D,repU_gred p g Hshift,Prod.fst,Prod.snd] using hr
      simpa [h,hi,hrr] using he.symm

/-- General graph obstruction independently of Fourier arithmetic.
The last premise encodes the exceptional valuation-two forbidden differences. -/
theorem no_graph_obstruction (g : U p → R p) (D : R p) (hD : red p D ≠ 0)
    (Hshift : ∀ u c, red p (g (u+shiftU p c)) = red p (g u)+c)
    (Hglobal :
      (∀ u u', redU p u ≠ redU p u' → red p (g u) = red p (g u') → g u = g u') ∨
      (∀ u u', redU p u ≠ redU p u' → g u ≠ g u'))
    (Hblock : ∀ b b' c c' : P p, b ≠ b' →
      g (blockU p b c) - g (blockU p b' c') ≠
      D*((lift p b+(p:R p)*lift p c) - (lift p b'+(p:R p)*lift p c'))) : False := by
  obtain ⟨h,hh,Hh⟩ := local_section p g Hshift Hglobal
  let T (b : P p) := red p (g (blockU p b 0))
  have Hred (b c : P p) : red p (g (blockU p b c)) = T b + c := by
    have he : blockU p b 0 + shiftU p c = blockU p b c := by
      simp [blockU,shiftU,liftU]
    rw [← he,Hshift]
  have HG (b c : P p) : g (blockU p b c) = h (T b + c) := by
    rw [Hh _ (redU_block p b c),Hred]
  apply no_carry_graph p h T D hh hD
  intro t b b' Hq
  by_contra hn
  let c := t + red p D*b - T b
  let c' := t + red p D*b' - T b'
  have hC : T b + c = t + red p D*b := by dsimp [c]; abel
  have hC' : T b' + c' = t + red p D*b' := by dsimp [c']; abel
  apply Hblock b b' c c' hn
  rw [HG,HG,hC,hC']
  change h (t+red p D*b) - D*(lift p b+(p:R p)*lift p c) =
      h (t+red p D*b') - D*(lift p b'+(p:R p)*lift p c') at Hq
  rw [mul_sub]
  exact sub_eq_sub_iff_sub_eq_sub.mp Hq

#print axioms no_graph_obstruction
end UniversalFuglede
