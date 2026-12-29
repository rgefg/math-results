import Analytic
noncomputable section
namespace GC
set_option maxHeartbeats 1400000
abbrev Vec (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def dot (x y : Vec n) := ∑ i, x i * y i
def N (x : Vec n) := dot x x

def bump (x : Vec n) (i : Fin n) (h : ℝ) : Vec n :=
   fun j => x j + if j=i then h else 0
lemma bump_zero (x : Vec n) (i : Fin n) : bump x i 0=x := by ext;simp [bump]
lemma dot_bump (x y : Vec n) (i : Fin n) (h k : ℝ) :
    dot (bump x i h) (bump y i k) = dot x y + h*y i+k*x i+h*k := by
  simp [dot,bump,add_mul,mul_add,Finset.sum_add_distrib]
  <;> ring
lemma N_bump (x : Vec n) (i : Fin n) (h : ℝ) :
    N (bump x i h)=N x + h*(2*x i+h) := by
  rw [N,N,dot_bump];ring

def L (m j : ℕ) : ℝ := 2*((m:ℝ)+j)
def W (m j : ℕ) : ℝ := 2*(m:ℝ)+j-1
def d (j : ℕ) : ℝ := j+1
lemma dpos (j : ℕ) : 0<d j := by unfold d;positivity
lemma Ls (m j : ℕ) : L m (j+1)=L m j +2 := by unfold L;push_cast;ring
lemma Ws (m j : ℕ) : W m (j+1)=W m j +1 := by unfold W;push_cast;ring
lemma idLW (m j : ℕ) : L m j + j*W m j = d j * W m (j+1) := by
  unfold W L d;push_cast;ring

def pair (m : ℕ) (a b : ℝ) : ℕ → ℝ × ℝ
| 0 => (1,0)
| j+1 => let r := pair m a b j
         ((L m j*a*r.1-b*r.2)/d j,W m (j+1)*r.1)
def H (m : ℕ) (a b : ℝ) (j : ℕ) := (pair m a b j).1
def V (m : ℕ) (a b : ℝ) (j : ℕ) := (pair m a b j).2
lemma Hz (m : ℕ) (a b : ℝ) : H m a b 0=1 := rfl
lemma Vz (m : ℕ) (a b : ℝ) : V m a b 0=0 := rfl
lemma Hs (m j : ℕ) (a b : ℝ) :
    H m a b (j+1)=(L m j*a*H m a b j-b*V m a b j)/d j := rfl
lemma Vs (m j : ℕ) (a b : ℝ) :
    V m a b (j+1)=W m (j+1)*H m a b j := rfl
lemma recH (m j : ℕ) (a b : ℝ) :
    d j * H m a b (j+1) = L m j*a*H m a b j-b*V m a b j := by
  rw [Hs,mul_div_cancel₀ _ (dpos j).ne']

structure Jet where
  base : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

namespace Jet
def ev (p : Jet) (s t : ℝ) : ℝ := p.base + s*p.x + t*p.y + s*t*p.z
def con (c : ℝ) : Jet := ⟨c,0,0,0⟩
def linear (a b : ℝ) (p q : Jet) : Jet :=
  ⟨a*p.base + b*q.base,a*p.x+b*q.x,a*p.y+b*q.y,a*p.z+b*q.z⟩
def mul (h : ℝ) (p q : Jet) : Jet :=
  ⟨p.base*q.base,
   p.base*q.x+p.x*q.base+h*p.x*q.x,
   p.base*q.y+p.y*q.base+h*p.y*q.y,
   p.base*q.z+p.z*q.base+p.x*q.y+p.y*q.x+
     h*(p.x*q.z+p.z*q.x+p.y*q.z+p.z*q.y)+h^2*p.z*q.z⟩
lemma ev_con (c s t : ℝ) : (con c).ev s t=c := by simp [ev,con]
lemma ev_linear (a b : ℝ) (p q : Jet) (s t : ℝ) :
    (linear a b p q).ev s t = a*p.ev s t+b*q.ev s t := by unfold ev linear;dsimp;ring
lemma ev_mul (p q : Jet) {h s t : ℝ} (hs : s=0 ∨ s=h) (ht : t=0 ∨ t=h) :
    (mul h p q).ev s t=p.ev s t*q.ev s t := by
  rcases hs with rfl|hs <;> rcases ht with rfl|ht <;>
    simp only [ev,mul, *] <;> ring

def A (x y : Vec n) (i : Fin n) : Jet := ⟨dot x y,y i,x i,1⟩
def B (x y : Vec n) (i : Fin n) (h : ℝ) : Jet :=
  ⟨N x*N y,(2*x i+h)*N y,N x*(2*y i+h),(2*x i+h)*(2*y i+h)⟩
lemma ev_A (x y : Vec n) (i : Fin n) (s t : ℝ) :
    (A x y i).ev s t = dot (bump x i s) (bump y i t) := by simp [ev,A,dot_bump]
lemma ev_B (x y : Vec n) (i : Fin n) {h s t : ℝ} (hs : s=0 ∨ s=h) (ht : t=0 ∨ t=h) :
    (B x y i h).ev s t=N (bump x i s)*N (bump y i t) := by
  rw [N_bump,N_bump]
  rcases hs with rfl|hs <;> rcases ht with rfl|ht <;> simp only [ev,B, *] <;> ring

def raw (m : ℕ) (x y : Vec n) (i : Fin n) (h : ℝ) : ℕ → Jet × Jet
| 0 => (con 1,con 0)
| j+1 => let r := raw m x y i h j
         (linear (L m j/d j) (-1/d j) (mul h (A x y i) r.1) (mul h (B x y i h) r.2),
          linear (W m (j+1)) 0 r.1 r.1)
def U (m j : ℕ) (x y : Vec n) (h : ℝ) (i : Fin n) := (raw m x y i h j).1
def T (m j : ℕ) (x y : Vec n) (h : ℝ) (i : Fin n) := (raw m x y i h j).2

lemma evaluate (m j : ℕ) (x y : Vec n) (i : Fin n) {h s t : ℝ}
    (hs : s=0 ∨ s=h) (ht : t=0 ∨ t=h) :
    let a := dot (bump x i s) (bump y i t)
    let b := N (bump x i s)*N (bump y i t)
    (U m j x y h i).ev s t = H m a b j ∧ (T m j x y h i).ev s t = V m a b j := by
  induction j with
  | zero => exact ⟨ev_con 1 s t,ev_con 0 s t⟩
  | succ j ih =>
    dsimp only
    simp only [U,T,raw,ev_linear,ev_mul _ _ hs ht,ev_A,ev_B _ _ _ hs ht]
    unfold U T at ih
    rw [ih.1,ih.2,Hs,Vs]
    constructor <;>ring
end Jet
end GC
