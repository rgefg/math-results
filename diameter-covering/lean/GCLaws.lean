import GCSums
noncomputable section
namespace GC.Jet
set_option maxHeartbeats 2500000
variable {n m j : ℕ} {x y : Vec n}

def Z (m j : ℕ) (a b : ℝ) :=
  (L m j-2)*a*V m a b j-j*W m j*H m a b j
lemma Zs (m j : ℕ) (a b : ℝ) :
    Z m (j+1) a b = W m (j+1)*b*V m a b j := by
  rw [Z,Ls,Vs,add_sub_cancel_right, Nat.cast_succ]
  have h := recH m j a b
  unfold d at h
  linear_combination - W m (j+1)*h

structure Laws (m j : ℕ) (x y : Vec n) : Prop where
  ex : sx x (U m j x y 0) = j * H m (dot x y) (N x*N y) j
  ey : sy y (U m j x y 0) = j * H m (dot x y) (N x*N y) j
  cx : sx y (U m j x y 0) = N y * V m (dot x y) (N x*N y) j
  cy : sy x (U m j x y 0) = N x * V m (dot x y) (N x*N y) j
  cz : sz (U m j x y 0) = L m j * V m (dot x y) (N x*N y) j
  fx : sx x (T m j x y 0) = (j-1:ℝ)*V m (dot x y) (N x*N y) j
  fy : sy y (T m j x y 0) = (j-1:ℝ)*V m (dot x y) (N x*N y) j
  dx : N x * sx y (T m j x y 0) = Z m j (dot x y) (N x*N y)
  dy : N y * sy x (T m j x y 0) = Z m j (dot x y) (N x*N y)
  dz : (N x*N y) * sz (T m j x y 0) = (L m j-2) * Z m j (dot x y) (N x*N y)

lemma homogeneous (A B D E : ℝ) :
    L m j/d j*(A*((j:ℝ)*D)+D*A)+(-1/d j)*(B*((j-1:ℝ)*E)+2*B*E) =
      ((j:ℝ)+1)*((L m j*A*D-B*E)/d j) := by ring

lemma mixed (A B D E J : ℝ) (h : B = (L m j-2)*A*E-j*W m j*D) :
    L m j/d j*(A*(J*E)+D*J)+(-1/d j)*(J*B+2*J*E*A)=J*(W m (j+1)*D) := by
  have hz := (dpos j).ne'
  rw [h,div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff hz]
  linear_combination (J*D) * idLW m j

lemma laplace (A B D E : ℝ) (h : B = (L m j-2)*A*E-j*W m j*D)
    (hn : (n:ℝ) + 2*j = L m j + 2) :
    L m j/d j*(A*(L m j*E)+(n:ℝ)*D+j*D+j*D) +
      (-1/d j)*((L m j-2)*B+(4*E)*A+2*B+2*B) =
      (L m j+2)*(W m (j+1)*D) := by
  have hz := (dpos j).ne'
  rw [h,div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff hz]
  linear_combination (L m j*D)*hn + ((L m j+2)*D)*idLW m j

lemma laws (m j : ℕ) (x y : Vec n) (hn : n=2*m+2) : Laws m j x y := by
  induction j with
  | zero =>
    constructor <;> simp [U,T,raw,con,sx,sy,sz,Hz,Vz,Z]
  | succ j ih =>
    have he := Hbase m j x y
    have hf := Vbase m j x y
    constructor
    · rw [Us,xl,xa _ _ _ he,xb _ _ _ hf,ih.ex,ih.fx,Nat.cast_succ,Hs]
      change _ + _ * (_ + _ * N x) = _
      rw [show 2*N y*V m (dot x y) (N x*N y) j*N x =
          2*(N x*N y)*V m (dot x y) (N x*N y) j by ring]
      exact homogeneous _ _ _ _
    · rw [Us,yl,ya _ _ _ he,yb _ _ _ hf,ih.ey,ih.fy,Nat.cast_succ,Hs,dot_comm x y]
      change _ + _ * (_ + _ * N y) = _
      rw [show 2*N x*V m (dot x y) (N x*N y) j*N y =
          2*(N x*N y)*V m (dot x y) (N x*N y) j by ring]
      exact homogeneous _ _ _ _
    · rw [Us,xl,xa _ _ _ he,xb _ _ _ hf,ih.cx,dot_comm x y,Vs,
        mul_comm (N x) (N y),mul_assoc (N y) (N x),ih.dx,mul_comm (N y) (N x)]
      exact mixed _ _ _ _ _ rfl
    · rw [Us,yl,ya _ _ _ he,yb _ _ _ hf,ih.cy,Vs,
        mul_assoc (N x) (N y) (sy _ _),ih.dy]
      exact mixed _ _ _ _ _ rfl
    · rw [Us,zl,za _ _ he,zb _ _ hf,ih.ex,ih.ey,ih.cz,ih.dz,
        mul_assoc 2 (N y) (sy _ _),mul_assoc 2 (N x) (sx _ _),ih.dx,ih.dy,Ls,Vs]
      apply laplace _ _ _ _ rfl
      rw [hn,L];push_cast;ring
    · rw [Ts,xl,ih.ex,Nat.cast_succ,Vs];ring
    · rw [Ts,yl,ih.ey,Nat.cast_succ,Vs];ring
    · rw [Ts,xl,ih.cx,Zs];ring
    · rw [Ts,yl,ih.cy,Zs];ring
    · rw [Ts,zl,ih.cz,Zs,Ls];ring

#print axioms laws
end GC.Jet
