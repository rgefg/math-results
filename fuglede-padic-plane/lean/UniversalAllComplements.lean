import UniversalF1Support
import UniversalObstruction

open scoped BigOperators
namespace UniversalFuglede
variable (p:ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

theorem complement_all (f:H p) (hf:F p f) :
    ∃ T:Finset (H p),TilePair p (base p) T ∧ ¬ CycloZero p T f := by
  rcases hf with h1|h2|h3|h4|h5|h6
  · exact F1_support p f h1
  · exact ⟨line p 0,tile_horizontal p,horizontal_support p f h2⟩
  · exact F0_support p f h3
  · exact Fminus_support p f h4
  · exact ⟨line p 1,tile_diagonal p,F2_diag_support p f h5⟩
  · obtain ⟨c,w,hc,hneq,hx,hy⟩:=h6
    by_cases hw:red p w=0
    · exact F3_nonunit_support p f c w hc hw hx hy
    · exact F3_unit_support p f c w hc hneq hw hx hy

theorem tile_base_card : (base p).card=p^3 := by
  classical
  unfold base
  rw [Finset.card_image_of_injective _ (basePoint_inj p),Finset.card_univ,Fintype.card_prod,Fintype.card_prod,ZMod.card]
  simp [pow_succ,Nat.mul_assoc]

theorem tile_complement_card (T:Finset (H p)) (h:TilePair p (base p) T) :
    T.card=p^4 := by
  have H := Fintype.card_congr (Equiv.ofBijective _ h)
  rw [Fintype.card_prod] at H
  change Fintype.card (↑(base p) : Type) * Fintype.card (↑T : Type)=Fintype.card (UniversalFuglede.H p) at H
  simp only [Fintype.card_prod,Fintype.card_coe,ZMod.card,tile_base_card] at H
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out:p.Prime).pos 3)
  rw [H]
  ring

#print axioms complement_all
#print axioms tile_complement_card
end UniversalFuglede
