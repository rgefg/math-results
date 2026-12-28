import UniversalObstruction

namespace UniversalFuglede
variable (p : ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

def shiftHom : P p →+ U p := scaleHom p (p^3) (p^4) (by ring)
def topV : P p →+ V p := scaleHom p (p^2) (p^3) (by ring)

theorem shiftHom_apply (x : P p) : shiftHom p x=shiftU p x := by
  rw [shiftHom,scale_apply,Nat.cast_pow,shiftU,liftU]

theorem topV_apply (x : P p) : topV p x=(p:V p)^2*liftV p x := by
  rw [topV,scale_apply,Nat.cast_pow,liftV]

theorem shiftHom_inj : Function.Injective (shiftHom p) :=
  scale_inj _ _ _ _ (Nat.pow_pos (Fact.out : p.Prime).pos)

theorem topV_inj : Function.Injective (topV p) :=
  scale_inj _ _ _ _ (Nat.pow_pos (Fact.out : p.Prime).pos)

theorem redU_shiftHom (x : P p) : redU p (shiftHom p x)=0 := by
  rw [shiftHom_apply,redU_shift]
theorem toV_shiftHom (x : P p) : toV p (shiftHom p x)=0 := by
  rw [shiftHom_apply,toV_shift]
theorem redV_topV (x : P p) : redV p (topV p x)=0 := by
  simp [topV_apply,ZMod.natCast_self]
theorem toRV_topV (x : P p) : toRV p (topV p x)=0 := by
  simp [topV_apply,pow_two,p_sq_zero]
theorem spec_redV_liftV (x : P p) : redV p (liftV p x)=x := by
  rw [liftV,map_natCast,ZMod.natCast_zmod_val]
theorem spec_toV_liftVU (x : V p) : toV p (liftVU p x)=x := by
  rw [liftVU,map_natCast,ZMod.natCast_zmod_val]
theorem spec_toRV_liftRV (x : R p) : toRV p (liftRV p x)=x := by
  rw [liftRV,map_natCast,ZMod.natCast_zmod_val]
theorem spec_redV_liftRV (x : R p) : redV p (liftRV p x)=red p x := by
  rw [liftRV,map_natCast,red,ZMod.castHom_apply,ZMod.cast_eq_val]
theorem spec_redU_liftVU (x : V p) : redU p (liftVU p x)=redV p x := by
  rw [← redV_toV,spec_toV_liftVU]
theorem redV_beta : redV p (beta p) = -1 := by
  simp [beta,ZMod.natCast_self]

theorem v_p_cube_zero : (p:V p)^3=0 := by
  rw [← Nat.cast_pow,ZMod.natCast_self]

theorem u_p_four_zero : (p:U p)^4=0 := by
  rw [← Nat.cast_pow,ZMod.natCast_self]

theorem embU_top (c : P p) : embU p ((p:R p)*lift p c) = shiftHom p c := by
  simpa [blockU,shiftHom_apply,lift,liftU] using embU_digit p 0 c

theorem embV_top (c : P p) : embV p ((p:R p)*lift p c) = topV p c := by
  rw [embV_mul_p,embV_apply,lift,topV_apply,liftV]
  have h := ZMod.val_natCast_of_lt (show c.val<p^2 by
    nlinarith [ZMod.val_lt c,(Fact.out : p.Prime).one_lt])
  rw [h]
  ring

theorem red_zero_repr (w : R p) (hw : red p w=0) :
    ∃ c : P p, w=(p:R p)*lift p c := by
  refine ⟨(w.val/p : ℕ),?_⟩
  conv_lhs => rw [digit_decompose p w]
  rw [hw]
  simp [lift]

theorem unit_R (w : R p) (hw : red p w≠0) : IsUnit w := by
  rw [← ZMod.natCast_zmod_val w,ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm,(Fact.out : p.Prime).coprime_iff_not_dvd,Nat.dvd_iff_mod_eq_zero]
  intro h
  apply hw
  apply ZMod.val_injective p
  rw [red_val,h,ZMod.val_zero]

theorem toRV_val (z : V p) : (toRV p z).val=z.val%p^2 := by
  rw [toRV,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]

theorem toV_val (z : U p) : (toV p z).val=z.val%p^3 := by
  rw [toV,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]

theorem spec_digitV (x : V p) : ∃ k : P p, x=liftRV p (toRV p x)+topV p k := by
  have hlt : x.val / p^2 < p := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (Fact.out : p.Prime).pos)).2
    rw [show p*p^2=p^3 by ring]
    exact ZMod.val_lt x
  use (x.val/p^2 : ℕ)
  rw [liftRV,toRV_val,topV_apply,liftV,ZMod.val_natCast_of_lt hlt]
  rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]

theorem digitU (x : U p) : ∃ k : P p, x=liftVU p (toV p x)+shiftHom p k := by
  have hlt : x.val / p^3 < p := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (Fact.out : p.Prime).pos)).2
    rw [show p*p^3=p^4 by ring]
    exact ZMod.val_lt x
  use (x.val/p^3 : ℕ)
  rw [liftVU,toV_val,shiftHom_apply,shiftU,liftU,ZMod.val_natCast_of_lt hlt]
  rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]

/-- Finite p³-element family with every nonzero pairwise difference in F. -/
def FFamily (C : Finset (H p)) : Prop :=
  C.card=p^3 ∧ ∀ x∈C, ∀ y∈C, x≠y → F p (x-y)

/-- A convenient indexed proof of a family containing a prescribed frequency. -/
theorem make_FFamily {I : Type*} [Fintype I] (m : I → H p) (hc : Fintype.card I=p^3)
    (hi : Function.Injective m)
    (hd : ∀ i j : I, i≠j → F p (m i-m j)) (i j : I) :
    ∃ C : Finset (H p), FFamily p C ∧ m i∈C ∧ m j∈C := by
  classical
  refine ⟨Finset.univ.image m, ⟨?_,?_⟩,?_,?_⟩
  · simpa [Finset.card_image_of_injective _ hi] using hc
  · intro x hx y hy hne
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    exact hd a b (fun h => hne (congrArg m h))
  · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩

theorem family_Fv (f : H p) (hf : Fv p f) :
    ∃ C : Finset (H p), FFamily p C ∧ 0∈C ∧ f∈C := by
  obtain ⟨hx,hy⟩ := hf
  let m (v : V p) : H p := (0,v)
  have hi : Function.Injective m := fun a b h => congrArg Prod.snd h
  have hd (a b : V p) (h : a≠b) : F p (m a-m b) := by
    right; left
    simp [m,Fv,sub_ne_zero,h]
  obtain ⟨C,hC,h0,hf⟩ := make_FFamily p m (ZMod.card _) hi hd 0 f.2
  refine ⟨C,hC,h0,?_⟩
  have he : m f.2=f := Prod.ext hx.symm rfl
  rwa [← he]

theorem family_F1 (f : H p) (hf : F1 p f) :
    ∃ C : Finset (H p), FFamily p C ∧ 0∈C ∧ f∈C := by
  classical
  obtain ⟨hv,huv⟩ := hf
  let r := redV p f.2
  let t := redU p f.1+r
  let φ := Equiv.swap r t
  have hr : r≠0 := hv
  have ht : t≠0 := huv
  have hφ0 : φ 0=0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm hr) (Ne.symm ht)
  have hφr : φ r=t := Equiv.swap_apply_left _ _
  let u (j : P p) : U p := if j=r then f.1 else liftU p (φ j-j)
  have hu (j : P p) : redU p (u j)+j=φ j := by
    dsimp [u]
    split_ifs with h
    · rw [h,hφr]
    · rw [redU_lift]; abel
  let m (v : V p) : H p := (u (redV p v),v)
  have hi : Function.Injective m := fun a b h => congrArg Prod.snd h
  have hd (a b : V p) (h : a≠b) : F p (m a-m b) := by
    by_cases hrab : redV p a=redV p b
    · right; left
      simp [m,Fv,hrab,sub_ne_zero,h]
    · left
      change redV p (a-b)≠0 ∧ redU p (u (redV p a)-u (redV p b))+redV p (a-b)≠0
      rw [map_sub,map_sub,sub_ne_zero]
      refine ⟨hrab,?_⟩
      have hne : φ (redV p a) ≠ φ (redV p b) := fun h => hrab (φ.injective h)
      intro hz
      apply hne
      rw [← hu,← hu]
      linear_combination hz
  obtain ⟨C,hC,h0,hf⟩ := make_FFamily p m (ZMod.card _) hi hd 0 f.2
  refine ⟨C,hC,?_,?_⟩
  · have hz : m 0=0 := by simp [m,u,Ne.symm hr,hφ0,liftU]
    simpa [hz] using h0
  · simpa [m,u,r] using hf

theorem family_F2 (f : H p) (hf : F2 p f) :
    ∃ C : Finset (H p), FFamily p C ∧ 0∈C ∧ f∈C := by
  obtain ⟨W,hW,hx,hy⟩ := hf
  let m (z : R p × P p) : H p := (embU p z.1,-embV p z.1+liftV p z.2)
  have hi : Function.Injective m := by
    intro a b h
    have h1 := embU_inj p (congrArg Prod.fst h)
    have h2 := congrArg (redV p ∘ Prod.snd) h
    simp [m,redV_embV,spec_redV_liftV] at h2
    exact Prod.ext h1 h2
  have hd (a b : R p × P p) (h : a≠b) : F p (m a-m b) := by
    by_cases hj : a.2=b.2
    · let w := a.1-b.1
      have hw : w≠0 := fun he => h (Prod.ext (sub_eq_zero.mp he) hj)
      have he : m a-m b=(embU p w,-embV p w) := by
        ext <;> simp [m,w,map_sub,hj] <;> abel
      rw [he]
      by_cases hw0 : red p w=0
      · obtain ⟨c,hc⟩ := red_zero_repr p w hw0
        have hc0 : c≠0 := by intro hz; subst c; simp [lift] at hc; exact hw hc
        right; right; right; right; right
        refine ⟨c,-(p:R p)*lift p c,hc0,by simp [red_lift,ZMod.natCast_self,hc0,ne_comm], ?_, ?_⟩
        · rw [hc,embU_top,shiftHom_apply]
        · change -embV p w=(p:V p)*liftRV p (-(p:R p)*lift p c)
          rw [hc,← map_neg,← neg_mul,embV_apply,liftRV]
      · right; right; right; right; left
        exact ⟨w,hw0,embU_apply p w,by rw [embV_apply,liftRV]; ring⟩
    · left
      change redV p (-embV p a.1+liftV p a.2-(-embV p b.1+liftV p b.2))≠0 ∧
        redU p (embU p a.1-embU p b.1)+redV p (-embV p a.1+liftV p a.2-(-embV p b.1+liftV p b.2))≠0
      have hU (w : R p) : redU p (embU p w)=0 := by simp [embU_apply,ZMod.natCast_self]
      simp [hU,redV_embV,spec_redV_liftV,sub_ne_zero,hj]
  obtain ⟨C,hC,h0,hf⟩ := make_FFamily p m (by simp [Fintype.card_prod,ZMod.card,pow_succ]) hi hd (0,0) (W,0)
  refine ⟨C,hC,?_,?_⟩
  · simpa [m,liftV] using h0
  · have he : m (W,0)=f := by
      apply Prod.ext
      · simpa [m,embU_apply,liftRU] using hx.symm
      · simpa [m,embV_apply,liftRV,liftV,neg_mul] using hy.symm
    rwa [← he]

theorem family_F3_unit (f : H p) (c : P p) (W : R p)
    (hc : c≠0) (hWc : red p W≠c) (hW : red p W≠0)
    (hx : f.1=shiftU p c) (hy : f.2=(p:V p)*liftRV p W) :
    ∃ C : Finset (H p), FFamily p C ∧ 0∈C ∧ f∈C := by
  let m (z : R p × P p) : H p :=
    (shiftHom p (c*red p z.1),embV p (W*z.1)+liftV p z.2)
  have hi : Function.Injective m := by
    intro a b h
    have h2 := congrArg (redV p ∘ Prod.snd) h
    have h2' : a.2=b.2 := by simpa [m,redV_embV,spec_redV_liftV] using h2
    have h1' := congrArg Prod.snd h
    change embV p (W*a.1)+liftV p a.2=embV p (W*b.1)+liftV p b.2 at h1'
    rw [h2'] at h1'
    exact Prod.ext ((unit_R p W hW).mul_left_cancel (embV_inj p (add_right_cancel h1'))) h2'
  have hd (a b : R p × P p) (h : a≠b) : F p (m a-m b) := by
    by_cases hj : a.2=b.2
    · let w := a.1-b.1
      have hw : w≠0 := fun he => h (Prod.ext (sub_eq_zero.mp he) hj)
      have he : m a-m b=(shiftHom p (c*red p w),embV p (W*w)) := by
        ext <;> simp [m,w,map_sub,mul_sub,hj]
      rw [he]
      by_cases hr : red p w=0
      · right; left
        simp only [hr,mul_zero,map_zero,Fv]
        refine ⟨trivial,?_⟩
        intro hz
        apply hw
        apply (unit_R p W hW).mul_left_cancel
        apply embV_inj p
        simpa using hz
      · right; right; right; right; right
        refine ⟨c*red p w,W*w,mul_ne_zero hc hr,?_,shiftHom_apply p _,embV_apply p _⟩
        rw [map_mul]
        intro heq
        exact hWc (mul_right_cancel₀ hr heq)
    · left
      simp [m,F1,redU_shiftHom,redV_embV,spec_redV_liftV,sub_ne_zero,hj]
  obtain ⟨C,hC,h0,hf⟩ := make_FFamily p m (by simp [Fintype.card_prod,ZMod.card,pow_succ]) hi hd (0,0) (1,0)
  refine ⟨C,hC,?_,?_⟩
  · simpa [m,liftV] using h0
  · have he : m (1,0)=f := by
      apply Prod.ext
      · simpa [m,shiftHom_apply] using hx.symm
      · simpa [m,embV_apply,liftRV,liftV] using hy.symm
    rwa [← he]

theorem family_F3_nonunit (f : H p) (c : P p) (W : R p)
    (hc : c≠0) (hW : red p W=0)
    (hx : f.1=shiftU p c) (hy : f.2=(p:V p)*liftRV p W) :
    ∃ C : Finset (H p), FFamily p C ∧ 0∈C ∧ f∈C := by
  obtain ⟨k,hk⟩ := red_zero_repr p W hW
  let m (z : P p × P p × P p) : H p :=
    (shiftHom p z.1,topV p z.2.1+liftV p z.2.2)
  have hi : Function.Injective m := by
    intro a b h
    have h1 : a.1=b.1 := shiftHom_inj p (congrArg Prod.fst h)
    have h3 := congrArg (redV p ∘ Prod.snd) h
    have h3' : a.2.2=b.2.2 := by simpa [m,redV_topV,spec_redV_liftV] using h3
    have h2 := congrArg Prod.snd h
    change topV p a.2.1+liftV p a.2.2=topV p b.2.1+liftV p b.2.2 at h2
    rw [h3'] at h2
    exact Prod.ext h1 (Prod.ext (topV_inj p (add_right_cancel h2)) h3')
  have hd (a b : P p × P p × P p) (h : a≠b) : F p (m a-m b) := by
    by_cases h3 : a.2.2=b.2.2
    · have he : m a-m b=(shiftHom p (a.1-b.1),topV p (a.2.1-b.2.1)) := by
        ext <;> simp [m,map_sub,h3]
      rw [he]
      by_cases h1 : a.1=b.1
      · right; left
        change shiftHom p (a.1-b.1)=0 ∧ topV p (a.2.1-b.2.1)≠0
        refine ⟨by simp [h1],?_⟩
        intro hz
        apply h
        exact Prod.ext h1 (Prod.ext (sub_eq_zero.mp (topV_inj p (by simpa using hz))) h3)
      · right; right; right; right; right
        refine ⟨a.1-b.1,(p:R p)*lift p (a.2.1-b.2.1),sub_ne_zero.mpr h1,?_,shiftHom_apply p _,?_⟩
        · simp [ZMod.natCast_self,sub_ne_zero,h1,ne_comm]
        · change topV p (a.2.1-b.2.1)=(p:V p)*liftRV p ((p:R p)*lift p (a.2.1-b.2.1))
          rw [liftRV,← embV_apply,embV_top]
    · left
      simp [m,F1,redU_shiftHom,redV_topV,spec_redV_liftV,sub_ne_zero,h3]
  obtain ⟨C,hC,h0,hf⟩ := make_FFamily p m (by simp [Fintype.card_prod,ZMod.card,pow_succ] <;> ring) hi hd (0,0,0) (c,k,0)
  refine ⟨C,hC,?_,?_⟩
  · simpa [m,liftV] using h0
  · have he : f.2 = topV p k := by
      rw [hy,liftRV,← embV_apply,hk,embV_top]
    have he2 : m (c,k,0)=f := by
      apply Prod.ext
      · simpa [m,shiftHom_apply] using hx.symm
      · simpa [m,liftV] using he.symm
    rwa [← he2]

theorem family_F3 (f : H p) (hf : F3 p f) :
    ∃ C : Finset (H p), FFamily p C ∧ 0∈C ∧ f∈C := by
  obtain ⟨c,W,hc,hWc,hx,hy⟩ := hf
  by_cases hW : red p W=0
  · exact family_F3_nonunit p f c W hc hW hx hy
  · exact family_F3_unit p f c W hc hWc hW hx hy

end UniversalFuglede
