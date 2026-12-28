import UniversalSpectra

namespace UniversalFuglede
variable (p : ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

def betaInv : V p := -1+(p:V p)-2*(p:V p)^2
theorem betaInv_mul : (beta p+(p:V p))*betaInv p=1 := by
  calc
    _ = 1+(p:V p)^3*(3-2*(p:V p)) := by unfold beta betaInv; ring
    _ = 1 := by rw [v_p_cube_zero,zero_mul,add_zero]

def primX (c : P p → V p) (T : P p → R p) (h : P p → Equiv.Perm (P p)) (r j : P p) : V p :=
  betaInv p*(liftRV p (T j)+topV p (h j r)-c r)
def primY (c : P p → V p) (T : P p → R p) (h : P p → Equiv.Perm (P p)) (r j : P p) : V p :=
  beta p*primX p c T h r j+c r
def primPt (c : P p → V p) (T : P p → R p) (h : P p → Equiv.Perm (P p))
    (z : P p × P p × P p) : H p :=
  (liftVU p (primX p c T h z.1 z.2.1)+shiftHom p z.2.2,primY p c T h z.1 z.2.1)

theorem primPt_toV (c : P p → V p) (T : P p → R p) (h : P p → Equiv.Perm (P p)) (z : P p × P p × P p) :
    toV p (primPt p c T h z).1 = primX p c T h z.1 z.2.1 := by
  simp [primPt,spec_toV_liftVU,toV_shiftHom]

theorem prim_line (c : P p → V p) (T : P p → R p) (h : P p → Equiv.Perm (P p)) (z : P p × P p × P p) :
    (primPt p c T h z).2=beta p*toV p (primPt p c T h z).1+c z.1 := by
  rw [primPt_toV]; rfl

theorem prim_transverse (c : P p → V p) (T : P p → R p) (h : P p → Equiv.Perm (P p)) (z : P p × P p × P p) :
    (primPt p c T h z).2+(p:V p)*toV p (primPt p c T h z).1 = liftRV p (T z.2.1)+topV p (h z.2.1 z.1) := by
  rw [prim_line,primPt_toV,primX]
  calc
    _ = (beta p+(p:V p))*betaInv p*(liftRV p (T z.2.1)+topV p (h z.2.1 z.1)-c z.1)+c z.1 := by ring
    _ = _ := by rw [betaInv_mul,one_mul,sub_add_cancel]

theorem prim_j (c : P p → V p) (T : P p → R p) (h : P p → Equiv.Perm (P p))
    (hT : ∀ j, red p (T j)=j) (z : P p × P p × P p) :
    redV p (primPt p c T h z).2=z.2.1 := by
  have he := congrArg (redV p) (prim_transverse p c T h z)
  simp [ZMod.natCast_self,spec_redV_liftRV,redV_topV,hT] at he
  exact he

theorem prim_r (c : P p → V p) (T : P p → R p) (h : P p → Equiv.Perm (P p))
    (hc : ∀ r, redV p (c r)=r) (z : P p × P p × P p) :
    redU p (primPt p c T h z).1 + redV p (primPt p c T h z).2=z.1 := by
  rw [prim_line,map_add,map_mul,redV_beta,redV_toV,hc]
  ring

theorem prim_zero (c : P p → V p) (T : P p → R p) (h : P p → Equiv.Perm (P p))
    (hc : c 0=0) (hT : T 0=0) (hh : h 0 0=0) : primPt p c T h (0,0,0)=0 := by
  simp [primPt,primY,primX,hc,hT,hh,liftRV,liftVU]

theorem prim_inj (c : P p → V p) (T : P p → R p) (h : P p → Equiv.Perm (P p))
    (hc : ∀ r, redV p (c r)=r) (hT : ∀ j, red p (T j)=j) :
    Function.Injective (primPt p c T h) := by
  intro a b he
  have hr : a.1=b.1 := by
    rw [← prim_r p c T h hc a,← prim_r p c T h hc b,he]
  have hj : a.2.1=b.2.1 := by
    rw [← prim_j p c T h hT a,← prim_j p c T h hT b,he]
  have hk := congrArg Prod.fst he
  change liftVU p (primX p c T h a.1 a.2.1)+shiftHom p a.2.2=
      liftVU p (primX p c T h b.1 b.2.1)+shiftHom p b.2.2 at hk
  rw [hr,hj] at hk
  exact Prod.ext hr (Prod.ext hj (shiftHom_inj p (add_left_cancel hk)))

theorem prim_differences (c : P p → V p) (T : P p → R p) (h : P p → Equiv.Perm (P p))
    (hc : ∀ r, redV p (c r)=r) (hT : ∀ j, red p (T j)=j)
    (a b : P p × P p × P p) (hne : a≠b) :
    F p (primPt p c T h a-primPt p c T h b) := by
  let x := primPt p c T h a
  let y := primPt p c T h b
  have hj : redV p (x.2-y.2)=a.2.1-b.2.1 := by rw [map_sub,prim_j p c T h hT a,prim_j p c T h hT b]
  have hr : redU p (x.1-y.1)+redV p (x.2-y.2)=a.1-b.1 := by
    rw [map_sub,map_sub]
    have h1 := prim_r p c T h hc a
    have h2 := prim_r p c T h hc b
    change redU p x.1 + redV p x.2=a.1 at h1
    change redU p y.1 + redV p y.2=b.1 at h2
    linear_combination h1-h2
  by_cases hrab : a.1=b.1
  · by_cases hjab : a.2.1=b.2.1
    · have hkab : a.2.2≠b.2.2 := fun hh => hne (Prod.ext hrab (Prod.ext hjab hh))
      have he : x-y=(shiftU p (a.2.2-b.2.2),0) := by
        ext
        · change liftVU p (primX p c T h a.1 a.2.1)+shiftHom p a.2.2-
              (liftVU p (primX p c T h b.1 b.2.1)+shiftHom p b.2.2)=shiftU p (a.2.2-b.2.2)
          rw [hrab,hjab,← shiftHom_apply,map_sub]
          abel
        · simp [x,y,primPt,hrab,hjab]
      change F p (x-y)
      rw [he]
      right; right; right; right; right
      refine ⟨a.2.2-b.2.2,0,sub_ne_zero.mpr hkab,by simpa [ne_comm] using sub_ne_zero.mpr hkab,rfl,by simp [liftRV]⟩
    · right; right; right; left
      have hu : redU p (x.1-y.1)≠0 := by
        rw [hrab,sub_self] at hr
        intro hz
        rw [hz,zero_add,hj] at hr
        exact hjab (sub_eq_zero.mp hr)
      change redU p (x.1-y.1)≠0 ∧ x.2-y.2=beta p*toV p (x.1-y.1)
      refine ⟨hu,?_⟩
      have ha := prim_line p c T h a
      have hb := prim_line p c T h b
      change x.2=beta p*toV p x.1+c a.1 at ha
      change y.2=beta p*toV p y.1+c b.1 at hb
      rw [map_sub,ha,hb,hrab]
      ring
  · by_cases hjab : a.2.1=b.2.1
    · right; right; left
      have hu : redU p (x.1-y.1)≠0 := by
        rw [hj,hjab,sub_self,add_zero] at hr
        rw [hr,sub_ne_zero]
        exact hrab
      have he : x.2-y.2+(p:V p)*toV p (x.1-y.1)=topV p (h b.2.1 a.1-h b.2.1 b.1) := by
        have ha := prim_transverse p c T h a
        have hb := prim_transverse p c T h b
        change x.2+(p:V p)*toV p x.1=liftRV p (T a.2.1)+topV p (h a.2.1 a.1) at ha
        change y.2+(p:V p)*toV p y.1=liftRV p (T b.2.1)+topV p (h b.2.1 b.1) at hb
        rw [hjab] at ha
        rw [map_sub,map_sub]
        linear_combination ha-hb
      change redU p (x.1-y.1)≠0 ∧ toRV p (x.2-y.2+(p:V p)*toV p (x.1-y.1))=0 ∧
        x.2-y.2+(p:V p)*toV p (x.1-y.1)≠0
      refine ⟨hu,by rw [he,toRV_topV],?_⟩
      rw [he]
      intro hz
      apply hrab
      apply (h b.2.1).injective
      apply sub_eq_zero.mp
      apply topV_inj p
      simpa using hz
    · left
      change redV p (x.2-y.2)≠0 ∧ redU p (x.1-y.1)+redV p (x.2-y.2)≠0
      exact ⟨by rwa [hj,sub_ne_zero],by rwa [hr,sub_ne_zero]⟩

/-- The two simultaneous equations determine the mod-p³ x-coordinate; all lifts occur. -/
theorem prim_contains (c : P p → V p) (T : P p → R p) (h : P p → Equiv.Perm (P p))
    (f : H p) (r j : P p)
    (hc : c r=f.2-beta p*toV p f.1)
    (hT : liftRV p (T j)+topV p (h j r)=f.2+(p:V p)*toV p f.1) :
    ∃ k, primPt p c T h (r,j,k)=f := by
  have hx : primX p c T h r j=toV p f.1 := by
    rw [primX,hc,hT]
    calc
      _ = betaInv p*(beta p+(p:V p))*toV p f.1 := by ring
      _ = _ := by rw [mul_comm (betaInv p),betaInv_mul,one_mul]
  have hy : primY p c T h r j=f.2 := by
    rw [primY,hx,hc]
    ring
  obtain ⟨k,hk⟩ := digitU p f.1
  use k
  exact Prod.ext (by simpa [primPt,hx] using hk.symm) hy

theorem prim_family (c : P p → V p) (T : P p → R p) (h : P p → Equiv.Perm (P p))
    (hc : ∀ r, redV p (c r)=r) (hT : ∀ j, red p (T j)=j)
    (hc0 : c 0=0) (hT0 : T 0=0) (hh0 : h 0 0=0)
    (f : H p) (r j : P p)
    (hcF : c r=f.2-beta p*toV p f.1)
    (hTF : liftRV p (T j)+topV p (h j r)=f.2+(p:V p)*toV p f.1) :
    ∃ C : Finset (H p), FFamily p C ∧ 0∈C ∧ f∈C := by
  obtain ⟨k,hk⟩ := prim_contains p c T h f r j hcF hTF
  obtain ⟨C,hC,h0,hf⟩ := make_FFamily p (primPt p c T h)
    (by simp [Fintype.card_prod,ZMod.card,pow_succ] <;> ring)
    (prim_inj p c T h hc hT) (prim_differences p c T h hc hT) (0,0,0) (r,j,k)
  exact ⟨C,hC,by rwa [prim_zero p c T h hc0 hT0 hh0] at h0,by rwa [hk] at hf⟩

theorem family_Fminus (f : H p) (hf : Fminus p f) :
    ∃ C : Finset (H p), FFamily p C ∧ 0∈C ∧ f∈C := by
  classical
  obtain ⟨hu,hv⟩ := hf
  let j := redV p f.2
  let z := f.2+(p:V p)*toV p f.1
  have hj : j≠0 := by
    dsimp [j]
    rw [hv,map_mul,redV_beta,redV_toV,neg_one_mul]
    simpa using hu
  have hz : red p (toRV p z)=j := by
    have hm : (red p).comp (toRV p)=redV p := RingHom.ext_zmod _ _
    change ((red p).comp (toRV p)) z=j
    rw [hm]
    simp [z,j,ZMod.natCast_self]
  obtain ⟨k,hk⟩ := spec_digitV p z
  let c : P p → V p := liftV p
  let T : P p → R p := fun v => if v=j then toRV p z else lift p v
  let h : P p → Equiv.Perm (P p) := fun v => if v=j then Equiv.swap 0 k else Equiv.refl _
  refine prim_family p c T h ?_ ?_ ?_ ?_ ?_ f 0 j ?_ ?_
  · exact spec_redV_liftV p
  · intro v
    dsimp [T]
    split_ifs with he
    · rwa [he]
    · exact red_lift p v
  · simp [c,liftV]
  · simp [T,Ne.symm hj,lift]
  · simp [h,Ne.symm hj]
  · simp [c,liftV,hv]
  · simpa [T,h,Equiv.swap_apply_left] using hk.symm

theorem family_F0 (f : H p) (hf : F0 p f) :
    ∃ C : Finset (H p), FFamily p C ∧ 0∈C ∧ f∈C := by
  classical
  obtain ⟨hu,hv,hz⟩ := hf
  let r := redU p f.1
  let z := f.2+(p:V p)*toV p f.1
  let Cval := f.2-beta p*toV p f.1
  have hr : r≠0 := hu
  have hv0 : redV p f.2=0 := by
    have hm : (red p).comp (toRV p)=redV p := RingHom.ext_zmod _ _
    have he := congrArg (red p) hv
    change ((red p).comp (toRV p)) z=red p 0 at he
    rw [hm] at he
    simpa [z,ZMod.natCast_self] using he
  have hcr : redV p Cval=r := by
    simp [Cval,hv0,redV_beta,redV_toV,r]
  obtain ⟨k,hk⟩ := spec_digitV p z
  have he : z=topV p k := by simpa [show toRV p z=0 from hv,liftRV] using hk
  have hk0 : k≠0 := by
    intro heq
    apply hz
    change z=0
    rw [he,heq,map_zero]
  let c : P p → V p := fun i => if i=r then Cval else liftV p i
  let T : P p → R p := lift p
  let h : P p → Equiv.Perm (P p) := fun j => if j=0 then Equiv.swap r k else Equiv.refl _
  refine prim_family p c T h ?_ ?_ ?_ ?_ ?_ f r 0 ?_ ?_
  · intro i
    dsimp [c]
    split_ifs with hi
    · rwa [hi]
    · exact spec_redV_liftV p i
  · exact red_lift p
  · simp [c,Ne.symm hr,liftV]
  · simp [T,lift]
  · simp [h,Equiv.swap_apply_of_ne_of_ne (Ne.symm hr) (Ne.symm hk0)]
  · simp [c,Cval]
  · simpa [T,h,lift,liftRV,Equiv.swap_apply_left] using he.symm

/-- Every prescribed forbidden difference has an explicit p³-point family
containing 0 and that difference, whose nonzero differences belong to F. -/
theorem family_all (f : H p) (hf : F p f) :
    ∃ C : Finset (H p), FFamily p C ∧ 0∈C ∧ f∈C := by
  rcases hf with hf|hf|hf|hf|hf|hf
  · exact family_F1 p f hf
  · exact family_Fv p f hf
  · exact family_F0 p f hf
  · exact family_Fminus p f hf
  · exact family_F2 p f hf
  · exact family_F3 p f hf

#print axioms family_all
end UniversalFuglede
