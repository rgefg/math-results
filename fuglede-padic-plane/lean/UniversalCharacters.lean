import UniversalZeros
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

open scoped BigOperators
namespace UniversalFuglede

/-- An injective multiplicative character of the cyclic additive group.
The ordinary complex primitive character is an instance; the proof is
valid over every characteristic-zero field admitting such a character. -/
structure PrimChar (n : ℕ) (K : Type*) [Field K] where
  eval : ZMod n → K
  map_zero : eval 0=1
  map_add : ∀ x y, eval (x+y)=eval x*eval y
  injective : Function.Injective eval

variable {K : Type*} [Field K] [CharZero K]

theorem PrimChar.ne_zero {n : ℕ} (χ : PrimChar n K) (x : ZMod n) : χ.eval x≠0 := by
  intro h
  have he := χ.map_add x (-x)
  rw [add_neg_cancel,χ.map_zero,h,zero_mul] at he
  exact one_ne_zero he

theorem PrimChar.ne_one {n : ℕ} (χ : PrimChar n K) {x : ZMod n} (hx : x≠0) :
    χ.eval x≠1 := by
  intro h
  apply hx
  apply χ.injective
  rwa [χ.map_zero]

theorem char_sum_zero_of_shift {n : ℕ} {J : Type*} [Fintype J] (χ : PrimChar n K)
    (f : J → ZMod n) (a : ZMod n) (ha : a≠0) (e : Equiv.Perm J)
    (he : ∀ x, f (e x)=f x+a) :
    ∑ i,χ.eval (f i)=0 := by
  have h : (∑ i,χ.eval (f i)) = (∑ i,χ.eval (f i))*χ.eval a := by
    calc
      _ = ∑ i,χ.eval (f (e i)) := (Equiv.sum_comp e _).symm
      _ = ∑ i,χ.eval (f i)*χ.eval a := by
        apply Finset.sum_congr rfl
        intro x _
        rw [he,χ.map_add]
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hx : (∑ i,χ.eval (f i))*(1-χ.eval a)=0 := by linear_combination h
  exact (mul_eq_zero.mp hx).resolve_right (sub_ne_zero.mpr (Ne.symm (χ.ne_one ha)))

variable (p : ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

theorem phase_symm (x f : H p) : phase p x f=phase p f x := by
  unfold phase; ring

theorem phase_add_right (x y z : H p) : phase p x (y+z)=phase p x y+phase p x z := by
  rw [phase_emb,phase_emb,phase_emb]
  change x.1*(y.1+z.1)+embVU p (x.2*(y.2+z.2))=_
  rw [mul_add,mul_add,map_add]
  abel

theorem phase_sub_right (x y z : H p) : phase p x (y-z)=phase p x y-phase p x z := by
  rw [phase_emb,phase_emb,phase_emb]
  change x.1*(y.1-z.1)+embVU p (x.2*(y.2-z.2))=_
  rw [mul_sub,mul_sub,map_sub]
  abel

theorem phase_zero (x : H p) : phase p x 0=0 := by simp [phase_emb]

def charSum (χ : PrimChar (p^4) K) (A : Finset (H p)) (f : H p) : K :=
  ∑ x ∈ A,χ.eval (phase p x f)

theorem charSum_zero_freq (χ : PrimChar (p^4) K) (A : Finset (H p)) :
    charSum p χ A 0=(A.card:K) := by
  simp [charSum,phase_zero,χ.map_zero]

theorem charSum_counts (χ : PrimChar (p^4) K) (A : Finset (H p)) (f : H p) :
    charSum p χ A f = ∑ t : U p,(countPhase p A f t:K)*χ.eval t := by
  classical
  unfold charSum
  rw [← Finset.sum_fiberwise_of_maps_to' (t:=Finset.univ)
    (g:=fun x => phase p x f) (fun _ _ => Finset.mem_univ _) χ.eval]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_const,nsmul_eq_mul,countPhase]

theorem cyclo_char_zero (χ : PrimChar (p^4) K) (A : Finset (H p)) (f : H p)
    (h : CycloZero p A f) : charSum p χ A f=0 := by
  classical
  rw [charSum_counts]
  let a := shiftU p (1:P p)
  let e : Equiv.Perm (U p) := Equiv.addRight a
  have he : (∑ t : U p,(countPhase p A f t:K)*χ.eval t) =
    (∑ t : U p,(countPhase p A f t:K)*χ.eval t)*χ.eval a := by
    calc
      _ = ∑ t : U p,(countPhase p A f (e t):K)*χ.eval (e t) :=
        (Equiv.sum_comp e _).symm
      _ = ∑ t : U p,((countPhase p A f t:K)*χ.eval t)*χ.eval a := by
        apply Finset.sum_congr rfl
        intro t _
        change (countPhase p A f (t+a):K)*χ.eval (t+a) = _
        rw [← h t 1,χ.map_add,mul_assoc]
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hz : (∑ t : U p,(countPhase p A f t:K)*χ.eval t)*(1-χ.eval a)=0 := by
    linear_combination he
  exact (mul_eq_zero.mp hz).resolve_right
    (sub_ne_zero.mpr (Ne.symm (χ.ne_one (shiftU_one_ne p))))

/-- Actual spectral pairs over a primitive character. -/
def CharSpectrum (χ : PrimChar (p^4) K) (A B : Finset (H p)) : Prop :=
    A.card=B.card ∧ ∀ x∈B, ∀ y∈B, x≠y → charSum p χ A (x-y)=0

theorem family_spectral (χ : PrimChar (p^4) K) (C : Finset (H p)) (hC : FFamily p C) :
    CharSpectrum p χ (base p) C := by
  refine ⟨by rw [base_card,hC.1],?_⟩
  intro x hx y hy hne
  exact cyclo_char_zero p χ _ _ (F_zero p _ (hC.2 x hx y hy hne))

/-- A square finite Fourier matrix has orthogonal columns iff it has
orthogonal rows. This is proved over arbitrary characteristic-zero fields. -/
theorem spectrum_symm (χ : PrimChar (p^4) K) (A B : Finset (H p))
    (hA : A.card≠0) (h : CharSpectrum p χ A B) : CharSpectrum p χ B A := by
  classical
  let IA := (↑A : Set (H p))
  let IB := (↑B : Set (H p))
  let e : IB ≃ IA := Fintype.equivOfCardEq (by simp [IA,IB,Fintype.card_coe,h.1])
  let M : Matrix IB IA K := Matrix.of (fun b a => χ.eval (phase p a.val b.val))
  let N : Matrix IA IB K := Matrix.of (fun a b => χ.eval (-phase p a.val b.val))
  let k : K := A.card
  have hk : k≠0 := by change (A.card:K)≠0; exact_mod_cast hA
  have hMN : M*N=k • (1 : Matrix IB IB K) := by
    ext b b'
    rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply]
    have hs : (∑ a : IA,M b a*N a b') = charSum p χ A (b.val-b'.val) := by
      change (∑ a : IA,χ.eval (phase p a.val b.val)*χ.eval (-phase p a.val b'.val))=_
      simp only [← χ.map_add,← sub_eq_add_neg,← phase_sub_right]
      unfold charSum
      exact (Finset.sum_subtype A (fun _ => Iff.rfl) (fun a => χ.eval (phase p a (b.val-b'.val)))).symm
    rw [hs]
    split_ifs with he
    · subst b'
      rw [sub_self,charSum_zero_freq]
      simp [k]
    · have hh := h.2 b.val b.property b'.val b'.property (fun e => he (Subtype.ext e))
      simp [hh]
  have h1 : M*(k⁻¹ • N)=1 := by
    rw [Matrix.mul_smul,hMN,smul_smul,inv_mul_cancel₀ hk,one_smul]
  have h2 : (k⁻¹ • N)*M=1 := (Matrix.mul_eq_one_comm_of_equiv e).mp h1
  have hNM : N*M=k • (1 : Matrix IA IA K) := by
    rw [Matrix.smul_mul] at h2
    have hh := congrArg (fun Z : Matrix IA IA K => k • Z) h2
    change k • (k⁻¹ • (N*M))=k • (1:Matrix IA IA K) at hh
    rw [smul_smul,mul_inv_cancel₀ hk,one_smul] at hh
    exact hh
  refine ⟨h.1.symm,?_⟩
  intro x hx y hy hxy
  let a : IA := ⟨y,hy⟩
  let a' : IA := ⟨x,hx⟩
  have he : a≠a' := fun hne => hxy ((congrArg Subtype.val hne).symm)
  have hentry := congrArg (fun M : Matrix IA IA K => M a a') hNM
  change (N*M) a a'=(k • (1 : Matrix IA IA K)) a a' at hentry
  rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply_ne he,smul_zero] at hentry
  have hs : (∑ b : IB,N a b*M b a')=charSum p χ B (x-y) := by
    change (∑ b : IB,χ.eval (-phase p y b.val)*χ.eval (phase p x b.val))=_
    have hv (b : IB) : χ.eval (-phase p y b.val)*χ.eval (phase p x b.val)=χ.eval (phase p b.val (x-y)) := by
      rw [← χ.map_add,phase_sub_right,phase_symm p y _,phase_symm p x _]
      congr 1
      abel
    simp only [hv,charSum]
    exact (Finset.sum_subtype B (fun _ => Iff.rfl) (fun b => χ.eval (phase p b (x-y)))).symm
  rwa [hs] at hentry

theorem family_common_spectrum (χ : PrimChar (p^4) K) (C : Finset (H p)) (hC : FFamily p C) :
    CharSpectrum p χ C (base p) :=
  spectrum_symm p χ _ _ (by rw [base_card]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    (family_spectral p χ C hC)

#print axioms family_common_spectrum
end UniversalFuglede
