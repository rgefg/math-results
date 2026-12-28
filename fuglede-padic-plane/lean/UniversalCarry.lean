import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace UniversalFuglede
variable (p : ℕ) [Fact p.Prime]

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

abbrev P := ZMod p
abbrev R := ZMod (p^2)

def red : R p →+* P p :=
  ZMod.castHom (show p ∣ p^2 by simp [pow_two]) _

def lift (x : P p) : R p := x.val

theorem red_lift (x : P p) : red p (lift p x) = x := by
  unfold lift
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem red_p : red p (p : R p) = 0 := by
  rw [map_natCast, ZMod.natCast_self]

theorem p_sq_zero : (p : R p) * (p : R p) = 0 := by
  rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]

theorem red_val (x : R p) : (red p x).val = x.val % p := by
  unfold red
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

theorem digit_lt (x y : P p) : x.val + p * y.val < p^2 := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hp : 0 < p := (Fact.out : p.Prime).pos
  nlinarith [Nat.mul_le_mul_left p (show y.val ≤ p - 1 by omega),
             Nat.mul_sub_left_distrib p p 1, Nat.mul_one p, pow_two p]

theorem digit_val (x y : P p) :
    (lift p x + (p : R p) * lift p y).val = x.val + p * y.val := by
  unfold lift
  rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast_of_lt (digit_lt p x y)]

theorem red_digit (x y : P p) : red p (lift p x + (p : R p) * lift p y) = x := by
  simp [red_lift, red_p]

theorem digit_injective (x : P p) :
    Function.Injective (fun y : P p => lift p x + (p : R p) * lift p y) := by
  intro y z h
  have hv := congrArg ZMod.val h
  rw [digit_val, digit_val] at hv
  apply ZMod.val_injective p
  have hp : 0 < p := (Fact.out : p.Prime).pos
  nlinarith

theorem digit_decompose (z : R p) :
    z = lift p (red p z) + (p : R p) * lift p ((z.val / p : ℕ) : P p) := by
  have hlt : z.val / p < p := by
    apply (Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).2
    simpa [pow_two] using ZMod.val_lt z
  apply ZMod.val_injective (p^2)
  rw [digit_val, red_val, ZMod.val_natCast_of_lt hlt, Nat.mod_add_div]

theorem mul_eq_of_red_eq {x y : R p} (h : red p x = red p y) :
    (p : R p)*x = (p : R p)*y := by
  conv_lhs => rw [digit_decompose p x]
  conv_rhs => rw [digit_decompose p y]
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, p_sq_zero, zero_mul, zero_mul, add_zero, add_zero, h]

def fiberMap (t b : P p) : {r : R p // red p r = t} :=
  ⟨lift p t + (p : R p)*lift p b, red_digit p t b⟩

theorem fiberBijective (t : P p) : Function.Bijective (fiberMap p t) := by
  constructor
  · intro a b h
    exact digit_injective p t (congrArg Subtype.val h)
  · intro ⟨z,hz⟩
    use (z.val / p : ℕ)
    apply Subtype.ext
    change lift p t + (p : R p)*lift p ((z.val / p : ℕ) : P p) = z
    rw [← hz]
    exact (digit_decompose p z).symm

noncomputable def fiberEquiv (t : P p) :
    P p ≃ {r : R p // red p r = t} :=
  Equiv.ofBijective (fiberMap p t) (fiberBijective p t)

theorem sum_fiber (t : P p) (f : P p → R p)
    (hr : ∀ i, red p (f i) = t) (hi : Function.Injective f) :
    ∑ i, f i = (p : R p)*lift p t + (p : R p)*(∑ i : P p, lift p i) := by
  let g : P p → P p := fun i => (fiberEquiv p t).symm ⟨f i,hr i⟩
  have hg : Function.Injective g := by
    intro a b h
    apply hi
    exact congrArg Subtype.val ((fiberEquiv p t).symm.injective h)
  let e : P p ≃ P p := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg,rfl⟩)
  have hf (i : P p) : f i = lift p t + (p : R p)*lift p (e i) := by
    exact (congrArg Subtype.val ((fiberEquiv p t).apply_symm_apply ⟨f i,hr i⟩)).symm
  calc
    ∑ i, f i = ∑ i, (lift p t + (p : R p)*lift p (e i)) :=
      Finset.sum_congr rfl (fun i _ => hf i)
    _ = ∑ i : P p, (lift p t + (p : R p)*lift p i) :=
      Equiv.sum_comp e (fun i => lift p t + (p : R p)*lift p i)
    _ = (p : R p)*lift p t + (p : R p)*(∑ i : P p, lift p i) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, ZMod.card, nsmul_eq_mul]

def qfun (h : P p → R p) (T : P p → P p) (D : R p) (t b : P p) : R p :=
    h (t + red p D*b) - D * (lift p b + (p : R p)*lift p (t + red p D*b - T b))

theorem qfun_red (h : P p → R p) (T : P p → P p) (D : R p)
    (hh : ∀ i, red p (h i) = i) (t b : P p) :
    red p (qfun p h T D t b) = t := by
  simp [qfun, hh, red_lift, red_p]

theorem qfun_sum_constant (h : P p → R p) (T : P p → P p) (D : R p)
    (hD : red p D ≠ 0) (t : P p) :
    (∑ b, qfun p h T D t b) = ∑ b, qfun p h T D 0 b := by
  let d := red p D
  let e (s : P p) : P p ≃ P p := Equiv.ofBijective (fun b => s+d*b) (by
    apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨?_,rfl⟩
    intro a b hab
    exact mul_left_cancel₀ hD (add_left_cancel hab))
  -- multiplication by a nonzero field element, followed by a translation
  have he (s b : P p) : e s b = s + d*b := by rfl
  have hh (s : P p) : (∑ b, h (s + d*b)) = ∑ b, h b := by
    simp only [← he]; exact Equiv.sum_comp (e s) h
  have hc : red p (∑ b, lift p (t + d*b - T b)) =
      red p (∑ b, lift p (0 + d*b - T b)) := by
    simp [map_sum, red_lift, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ZMod.natCast_self]
  have hp := mul_eq_of_red_eq p hc
  simp only [qfun, ← show d = red p D from rfl,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hh t, hh 0, hp]

/-- The exact modular summation obstruction, for every prime p:
no such family of p-element fibers can be pointwise injective. -/
theorem no_carry_graph (h : P p → R p) (T : P p → P p) (D : R p)
    (hh : ∀ i, red p (h i) = i) (hD : red p D ≠ 0) :
    ¬ (∀ t : P p, Function.Injective (qfun p h T D t)) := by
  intro H
  have h0 := sum_fiber p 0 (qfun p h T D 0) (qfun_red p h T D hh 0) (H 0)
  have h1 := sum_fiber p 1 (qfun p h T D 1) (qfun_red p h T D hh 1) (H 1)
  have hc := qfun_sum_constant p h T D hD 1
  rw [h1,h0] at hc
  haveI : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  have he0 : lift p 0 = 0 := by simp [lift]
  have he1 : lift p 1 = 1 := by simp [lift,ZMod.val_one]
  rw [he0,he1,mul_zero,mul_one,zero_add] at hc
  have hz : (p : R p) = 0 := by exact add_right_cancel (hc.trans (zero_add _).symm)
  have hlt : p < p^2 := by nlinarith [(Fact.out : p.Prime).one_lt]
  have hval := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt hlt,ZMod.val_zero] at hval
  exact (Fact.out : p.Prime).ne_zero hval

#print axioms no_carry_graph
end UniversalFuglede
