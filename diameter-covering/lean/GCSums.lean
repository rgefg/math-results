import GCBase
noncomputable section
namespace GC.Jet
set_option maxHeartbeats 1600000
variable {n : ℕ}
abbrev Jets (n : ℕ) := Fin n → Jet
def sx (u : Vec n) (p : Jets n) := ∑ i, u i * (p i).x
def sy (u : Vec n) (p : Jets n) := ∑ i, u i * (p i).y
def sz (p : Jets n) := ∑ i, (p i).z
def lin (a b : ℝ) (p q : Jets n) : Jets n := fun i => linear a b (p i) (q i)
def ap (x y : Vec n) (p : Jets n) : Jets n := fun i => mul 0 (A x y i) (p i)
def bp (x y : Vec n) (p : Jets n) : Jets n := fun i => mul 0 (B x y i 0) (p i)

lemma xl (u : Vec n) (a b : ℝ) (p q : Jets n) : sx u (lin a b p q) = a*sx u p+b*sx u q := by
  simp only [sx,lin,linear,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
lemma yl (u : Vec n) (a b : ℝ) (p q : Jets n) : sy u (lin a b p q) = a*sy u p+b*sy u q := by
  simp only [sy,lin,linear,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
lemma zl (a b : ℝ) (p q : Jets n) : sz (lin a b p q) = a*sz p+b*sz q := by
  simp only [sz,lin,linear,Finset.mul_sum,←Finset.sum_add_distrib]

lemma dot_eq (x y : Vec n) : dot x y = ∑ i, x i*y i := rfl
variable {p : Jets n} {v : ℝ}
lemma xa (x y u : Vec n) (hv : ∀ i, (p i).base=v) :
    sx u (ap x y p)= dot x y * sx u p + v * dot u y := by
  rw [sx,sx,dot_eq u y,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ap,mul,A,hv]
  ring
lemma ya (x y u : Vec n) (hv : ∀ i, (p i).base=v) :
    sy u (ap x y p)= dot x y * sy u p + v * dot u x := by
  rw [sy,sy,dot_eq u x,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ap,mul,A,hv]
  ring
lemma za (x y : Vec n) (hv : ∀ i, (p i).base=v) :
    sz (ap x y p) = dot x y * sz p + n*v + sx x p + sy y p := by
  have hn : (n:ℝ)*v = ∑ _ : Fin n, v := by simp
  rw [sz,sz,sx,sy,hn,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ap,mul,A,hv]
  ring
lemma xb (x y u : Vec n) (hv : ∀ i, (p i).base=v) :
    sx u (bp x y p)= (N x*N y) * sx u p + (2*N y*v) * dot u x := by
  rw [sx,sx,dot_eq u x,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [bp,mul,B,hv]
  ring
lemma yb (x y u : Vec n) (hv : ∀ i, (p i).base=v) :
    sy u (bp x y p)= (N x*N y) * sy u p + (2*N x*v) * dot u y := by
  rw [sy,sy,dot_eq u y,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [bp,mul,B,hv]
  ring
lemma zb (x y : Vec n) (hv : ∀ i, (p i).base=v) :
    sz (bp x y p) = (N x*N y)*sz p + (4*v)*dot x y + (2*N y)*sy x p + (2*N x)*sx y p := by
  rw [sz,sz,sx,sy,dot_eq x y,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [bp,mul,B,hv]
  ring

lemma Hbase (m j : ℕ) (x y : Vec n) (i : Fin n) :
    (U m j x y 0 i).base=H m (dot x y) (N x*N y) j := by
  simpa only [ev,bump_zero,zero_mul,add_zero] using
    (evaluate m j x y i (h:=0) (s:=0) (t:=0) (.inl rfl) (.inl rfl)).1
lemma Vbase (m j : ℕ) (x y : Vec n) (i : Fin n) :
    (T m j x y 0 i).base=V m (dot x y) (N x*N y) j := by
  simpa only [ev,bump_zero,zero_mul,add_zero] using
    (evaluate m j x y i (h:=0) (s:=0) (t:=0) (.inl rfl) (.inl rfl)).2
lemma Us (m j : ℕ) (x y : Vec n) :
    U m (j+1) x y 0 = lin (L m j/d j) (-1/d j)
      (ap x y (U m j x y 0)) (bp x y (T m j x y 0)) := rfl
lemma Ts (m j : ℕ) (x y : Vec n) :
    T m (j+1) x y 0 = lin (W m (j+1)) 0 (U m j x y 0) (U m j x y 0) := rfl
lemma dot_comm (x y : Vec n) : dot y x = dot x y := by
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
#print axioms za
#print axioms zb
end GC.Jet
