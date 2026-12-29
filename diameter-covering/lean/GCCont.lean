import GCLaws
open Filter Topology
noncomputable section
namespace GC.Jet
set_option maxHeartbeats 1600000
variable {n : ℕ}

structure Smooth (p : ℝ → Jet) : Prop where
  cb : Continuous (fun h => (p h).base)
  cx : Continuous (fun h => (p h).x)
  cy : Continuous (fun h => (p h).y)
  cz : Continuous (fun h => (p h).z)

lemma smooth_const (p : Jet) : Smooth (fun _ => p) := by constructor <;> exact continuous_const
lemma smooth_lin {p q : ℝ → Jet} (hp : Smooth p) (hq : Smooth q) (a b : ℝ) :
    Smooth (fun h => linear a b (p h) (q h)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hp
  obtain ⟨h₅,h₆,h₇,h₈⟩ := hq
  constructor <;> simp only [linear] <;> fun_prop
lemma smooth_mul {p q : ℝ → Jet} (hp : Smooth p) (hq : Smooth q) :
    Smooth (fun h => mul h (p h) (q h)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hp
  obtain ⟨h₅,h₆,h₇,h₈⟩ := hq
  constructor <;> simp only [mul] <;> fun_prop
lemma smooth_U (m j : ℕ) (x y : Vec n) (i : Fin n) :
    Smooth (fun h => U m j x y h i) ∧ Smooth (fun h => T m j x y h i) := by
  induction j with
  | zero => exact ⟨smooth_const _,smooth_const _⟩
  | succ j ih =>
    have hb : Smooth (B x y i) := by constructor <;> simp only [B] <;> fun_prop
    exact ⟨smooth_lin (smooth_mul (smooth_const _) ih.1) (smooth_mul hb ih.2) _ _,
           smooth_lin ih.1 ih.1 _ _⟩

def partialK (m j : ℕ) (i : Fin n) (h : ℝ) (x y : Vec n) :=
  let p := U m j x y h i
  L m j ^2 * (x i*y i) * p.base -
   (L m j*N x) * (y i*p.x) - (L m j * N y) * (x i*p.y) + (N x*N y) * p.z

lemma partialK_cont (m j : ℕ) (i : Fin n) (x y : Vec n) :
    Continuous (fun h => partialK m j i h x y) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (smooth_U m j x y i).1
  unfold partialK
  dsimp only
  fun_prop

lemma partialK_sum (m j : ℕ) (x y : Vec n) (hn : n=2*m+2) :
    ∑ i, partialK m j i 0 x y = (L m j * d j) * H m (dot x y) (N x*N y) (j+1) := by
  let p := U m j x y 0
  have hh := laws m j x y hn
  calc
    _ = L m j^2 * (dot x y) * H m (dot x y) (N x*N y) j -
       (L m j*N x) * sx y p - (L m j*N y) * sy x p + (N x*N y) * sz p := by
      rw [dot_eq x y,sx,sy,sz,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,
        Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,
        ←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [partialK,p,Hbase,dot_eq x y]
    _ = _ := by
      unfold p
      rw [hh.cx,hh.cy,hh.cz,mul_assoc (L m j) (d j),recH]
      ring
#print axioms partialK_sum
end GC.Jet
