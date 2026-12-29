import GCPSD
open MM
open scoped RealInnerProductSpace
noncomputable section
namespace GC
set_option maxHeartbeats 1200000
variable {n D : ℕ}

def pad (D : ℕ) (x : E n) (i : Fin D) : ℝ :=
  if h : i.val < n then x ⟨i.val,h⟩ else 0

lemma p_dot (hn : n≤D) (x y : E n) :
    dot (pad D x) (pad D y) = ⟪x,y⟫ := by
  rw [dot,PiLp.inner_apply]
  symm
  apply Fintype.sum_of_injective (Fin.castLE hn) (Fin.castLE_injective hn)
  · intro i hi
    have hn' : ¬ i.val < n := by
      intro h
      exact hi ⟨⟨i.val,h⟩,Fin.ext rfl⟩
    simp [pad,hn']
  · intro i
    simp [pad,mul_comm]
lemma p_norm (hn : n≤D) (x : E n) (hx : ‖x‖=1) : N (pad D x)=1 := by
  rw [N,p_dot hn,real_inner_self_eq_norm_sq,hx,one_pow]

def Generating : Prop :=
  ∀ m : ℕ, 0 < m → ∀ t : ℝ, |t|≤1 → ∀ z : ℂ, ‖z‖<1 →
      HasSum (fun k : ℕ => (H m t 1 k : ℂ)*z^k) ((PB.quad t z ^ m)⁻¹)
theorem gegen (g : Generating) : MM.MC.Gegen := by
  intro n hn
  let m := n/2+1
  have hm : 0 < m := by omega
  have hl : n ≤ 2*m+2 := by omega
  refine ⟨m,by omega,by omega,fun t k => H m t 1 k, g m hm,fun t => ?_,?_⟩
  · simp only [Hz,Complex.ofReal_one]
  intro ι inst x q hx k
  let c := ∑ i, ∑ j, q i*q j*H m ⟪x i,x j⟫ 1 k
  refine ⟨c,?_,?_⟩
  · have hp := Jet.positive hm rfl k (fun i => pad (2*m+2) (x i)) q
    simp only [p_dot hl,p_norm hl _ (hx _),one_mul] at hp
    exact hp
  · simp only [c,Complex.ofReal_sum,Complex.ofReal_mul]
#print axioms gegen
end GC
