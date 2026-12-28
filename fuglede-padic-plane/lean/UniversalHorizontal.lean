import UniversalLiftTiles

open scoped BigOperators
namespace UniversalFuglede
variable (p:ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

theorem mul_contains_top (d n:ℕ) (hn:n=p^(d+1)) [NeZero n]
    (u:ZMod n) (hu:u≠0) (k:P p) :
    ∃ δ:ZMod n,δ*u=(p:ZMod n)^d*(k.val:ZMod n) := by
  have hdiv : u.val.gcd n ∣ p^(d+1) := hn ▸ Nat.gcd_dvd_right u.val n
  obtain ⟨j,hj,hg⟩:=(Nat.dvd_prime_pow (Fact.out:p.Prime)).1 hdiv
  have huv:0<u.val := Nat.pos_of_ne_zero (fun h=>hu ((ZMod.val_eq_zero _).1 h))
  have hlt : u.val.gcd n<n := lt_of_le_of_lt (Nat.le_of_dvd huv (Nat.gcd_dvd_left _ _)) (ZMod.val_lt u)
  have hj' : j≤d := by
    by_contra h
    have hEq : j=d+1 := by omega
    rw [hg,hEq,← hn] at hlt
    exact (lt_irrefl _ hlt)
  refine ⟨u⁻¹*(p:ZMod n)^(d-j)*(k.val:ZMod n),?_⟩
  calc
    _ = (u*u⁻¹)*(p:ZMod n)^(d-j)*(k.val:ZMod n) := by ring
    _ = _ := by
      rw [ZMod.mul_inv_eq_gcd,hg,Nat.cast_pow,← pow_add]
      congr 2;omega

noncomputable def linearCount (n:ℕ) [NeZero n] (u t:ZMod n) : ℕ :=
  (Finset.univ.filter (fun x:ZMod n=>x*u=t)).card

theorem linear_balance (n:ℕ) [NeZero n] (u t a:ZMod n) (h:∃ δ:ZMod n,δ*u=a) :
    linearCount n u t=linearCount n u (t+a) := by
  classical
  obtain ⟨δ,hδ⟩:=h
  unfold linearCount
  refine Finset.card_bij' (fun x _=>x+δ) (fun x _=>x-δ) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    rw [add_mul,hx,hδ]
  · intro x hx
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    rw [sub_mul,hx,hδ];abel
  · intro x hx; change x+δ-δ=x; exact add_sub_cancel_right _ _
  · intro x hx; change x-δ+δ=x; exact sub_add_cancel _ _

theorem count_horizontal (f:H p) (t:U p) :
    countPhase p (line p 0) f t=linearCount (p^4) f.1 t := by
  classical
  unfold countPhase line linearCount
  have H : (Finset.univ.image (linePoint p 0)).filter (fun x=>phase p x f=t) =
      (Finset.univ.filter (fun x:U p=>x*f.1=t)).image (linePoint p 0) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨a,rfl⟩,h⟩
      refine ⟨a,?_,rfl⟩
      simpa [phase_line,map_zero] using h
    · rintro ⟨a,ha,rfl⟩
      refine ⟨⟨a,rfl⟩,?_⟩
      simpa [phase_line,map_zero] using ha
  rw [H,Finset.card_image_of_injective]
  intro x y he
  exact congrArg Prod.fst he

theorem horizontal_zero_nonvertical (f:H p) (hf:f.1≠0) :
    CycloZero p (line p 0) f := by
  intro t k
  rw [count_horizontal,count_horizontal]
  apply linear_balance
  exact mul_contains_top p 3 (p^4) (by ring) f.1 hf k

theorem diagonal_vertical_zero (f:H p) (hf:Fv p f) :
    CycloZero p (line p 1) f := by
  classical
  intro t k
  -- vertical character on the diagonal repeats all p³ y digits
  have H (r:U p) : countPhase p (line p 1) f r=linearCount (p^4) (embVU p f.2) r := by
    unfold countPhase line linearCount
    have E : (Finset.univ.image (linePoint p 1)).filter (fun x=>phase p x f=r) =
        (Finset.univ.filter (fun x:U p=>x*embVU p f.2=r)).image (linePoint p 1) := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨⟨a,rfl⟩,h⟩
        refine ⟨a,?_,rfl⟩
        simpa [phase_line,hf.1] using h
      · rintro ⟨a,ha,rfl⟩
        refine ⟨⟨a,rfl⟩,?_⟩
        simpa [phase_line,hf.1] using ha
    rw [E,Finset.card_image_of_injective]
    intro x y he
    exact congrArg Prod.fst he
  rw [H,H]
  apply linear_balance
  have he:embVU p f.2≠0 := by
    intro h
    apply hf.2
    exact embVU_inj p (h.trans (map_zero _).symm)
  exact mul_contains_top p 3 (p^4) (by ring) _ he k

#print axioms horizontal_zero_nonvertical
#print axioms diagonal_vertical_zero
end UniversalFuglede
