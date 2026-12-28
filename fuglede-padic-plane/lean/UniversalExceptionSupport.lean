import UniversalExceptionTiles

open scoped BigOperators
namespace UniversalFuglede
variable (p:ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

theorem phase_slice (x:HH p) (f:H p) :
    phase p (embedSlice p x) f = embVU p (x.1*toV p f.1+x.2*f.2) := by
  unfold phase embedSlice
  change embVU p x.1*f.1+(p:U p)*liftVU p x.2*liftVU p f.2 = _
  have H (a:V p) (b:U p) : embVU p a*b=embVU p (a*toV p b) := by
    calc
      _ = (p:U p)* (liftVU p a*b) := by rw [embVU_apply];ring
      _ = embVU p (toV p (liftVU p a*b)) := (embVU_toV p _).symm
      _ = _ := by simp only [map_mul,toV_liftVU]
  rw [H]
  have H2 : (p:U p)*liftVU p x.2*liftVU p f.2=embVU p (x.2*f.2) := by
    rw [← embVU_apply,H,toV_liftVU]
  rw [H2,map_add]

theorem embVU_mod (x:V p) : toV p (embVU p x) = embV p (toRV p x) := by
  rw [embVU_apply,map_mul,map_natCast,toV_liftVU]
  have h:=embV_toR p (liftVU p x)
  rw [← toRV_toV,toV_liftVU] at h
  exact h.symm

theorem top_mul_left (x:V p) (k:P p) :
    x*topV p k=topV p (redV p x*k) := by
  rw [topV_apply]
  calc
    _ = (p:V p)^2*(x*liftV p k) := by ring
    _ = _ := by rw [mul_p2_redV,map_mul,redV_liftV]

theorem not_cyclo_unique (A:Finset (H p)) (f:H p) (hne:A.Nonempty)
    (huniq : ∀ x∈A,∀ y∈A,toV p (phase p x f)=toV p (phase p y f) →
      phase p x f=phase p y f) : ¬ CycloZero p A f := by
  classical
  intro hc
  obtain ⟨x,hx⟩:=hne
  let t:=phase p x f
  have hpos : 0<countPhase p A f t := by
    unfold countPhase
    apply Finset.card_pos.mpr
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  have hz : countPhase p A f (t+shiftU p (1:P p))=0 := by
    unfold countPhase
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨hy,he⟩:=Finset.mem_filter.mp hy
    have H : toV p (phase p x f)=toV p (phase p y f) := by
      rw [he,map_add,toV_shiftU,add_zero]
    have HH := huniq x hx y hy H
    rw [he] at HH
    have HH' : t+0=t+shiftU p (1:P p) := by rw [add_zero];exact HH
    exact shiftU_one_ne p (add_left_cancel HH').symm
  have h:=hc t (1:P p)
  rw [hz] at h
  omega

theorem support_of_section (A:Finset (H p)) (f:H p)
    (hne:A.Nonempty) (hu:redU p f.1≠0)
    (hf:∀ x∈A,∃ R0:R p, phase p x f=embVU p (toV p f.1*liftRV p R0)) :
    ¬ CycloZero p A f := by
  apply not_cyclo_unique p A f hne
  intro x hx y hy h
  obtain ⟨r,hr⟩:=hf x hx
  obtain ⟨s,hs⟩:=hf y hy
  rw [hr,hs] at h ⊢
  simp only [embVU_mod,map_mul,toRV_liftRV,toRV_toV] at h
  have hh:=embV_inj p h
  have unit : IsUnit (toR p f.1) := unit_R p _ (by simpa using hu)
  have hrs := unit.mul_left_cancel hh
  rw [hrs]

theorem exSlice_nonempty (Pfn:R p→Equiv.Perm (P p)) (h:R p→P p) :
    (sliceTile p (exSet p Pfn h)).Nonempty := by
  classical
  use embedSlice p (exPt p Pfn h 0 0)
  exact (slice_mem_iff p _ _).2 ⟨⟨exPt p Pfn h 0 0,(ex_mem_iff p _ _ _).2 ⟨0,0,rfl⟩⟩,rfl⟩

theorem Fminus_support (f:H p) (hf:Fminus p f) :
    ∃ T:Finset (H p),TilePair p (base p) T ∧ ¬ CycloZero p T f := by
  let Pfn:R p→Equiv.Perm (P p):=fun _=>Equiv.refl _
  let h:R p→P p:=fun _=>0
  refine ⟨sliceTile p (exSet p Pfn h),tile_exception p Pfn h,?_⟩
  apply support_of_section p _ f (exSlice_nonempty p Pfn h) hf.1
  intro x hx
  obtain ⟨⟨w,hw⟩,rfl⟩:=(slice_mem_iff p _ _).1 hx
  obtain ⟨R0,b,rfl⟩:=(ex_mem_iff p Pfn h _).1 hw
  use exV p R0 b
  rw [phase_slice,hf.2]
  congr 1
  calc
    _ = toV p f.1*((exPt p Pfn h R0 b).1-(1+2*(p:V p))*(exPt p Pfn h R0 b).2)
        +(p:V p)^2*toV p f.1*(exPt p Pfn h R0 b).2 := by unfold beta;ring
    _ = _ := by
      have HT : (p:V p)^2*toV p f.1*(exPt p Pfn h R0 b).2 =
          topV p (redU p f.1*red p b) := by
        rw [mul_assoc,mul_p2_redV,map_mul,redU_redV,exPt_red]
      rw [ex_star,HT,exS,mul_add,top_mul_left,redU_redV,add_assoc,← map_add]
      have hh : h (exV p R0 b)=0 := rfl
      rw [hh,zero_sub,mul_neg,neg_add_cancel,map_zero,add_zero]

theorem F0_support (f:H p) (hf:F0 p f) :
    ∃ T:Finset (H p),TilePair p (base p) T ∧ ¬ CycloZero p T f := by
  obtain ⟨hu,hl,hn⟩:=hf
  obtain ⟨W,hW⟩:=upperV_range p (f.2+(p:V p)*toV p f.1) hl
  rw [upperV_topV] at hW
  have hWn : W≠0 := by intro H;subst W;simp at hW; exact hn hW.symm
  let c := -W/redU p f.1
  have hc : c≠0 := div_ne_zero (neg_ne_zero.mpr hWn) hu
  have he : redU p f.1*c= -W := by unfold c; rw [mul_comm,div_mul_cancel₀ _ hu]
  let Pfn:R p→Equiv.Perm (P p):=fun _=>Equiv.mulLeft₀ c hc
  let h:R p→P p:=fun _=>0
  refine ⟨sliceTile p (exSet p Pfn h),tile_exception p Pfn h,?_⟩
  apply support_of_section p _ f (exSlice_nonempty p Pfn h) hu
  intro x hx
  obtain ⟨⟨w,hw⟩,rfl⟩:=(slice_mem_iff p _ _).1 hx
  obtain ⟨R0,b,rfl⟩:=(ex_mem_iff p Pfn h _).1 hw
  use R0
  rw [phase_slice]
  congr 1
  calc
    _ = toV p f.1*exR p Pfn R0 b+
        (f.2+(p:V p)*toV p f.1)*(exPt p Pfn h R0 b).2 := by
      unfold exPt;ring
    _ = _ := by
      have HT : topV p W * (exPt p Pfn h R0 b).2 =
          topV p (W*red p b) := by
        rw [mul_comm,top_mul_left,exPt_red,mul_comm]
      rw [← hW,exR,mul_add,top_mul_left,redU_redV,HT,add_assoc,← map_add]
      have HP : Pfn R0 (red p b)=c*red p b := rfl
      rw [HP,← mul_assoc,he,neg_mul,neg_add_cancel,map_zero,add_zero]

#print axioms Fminus_support
#print axioms F0_support
end UniversalFuglede
