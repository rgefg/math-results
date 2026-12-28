import UniversalSimpleTiles

open scoped BigOperators
namespace UniversalFuglede
variable (p:ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

def simpleApt (c:P p) (g:R p→P p→P p) (x:R p×P p×P p) : H p :=
  embedSlice p (simplePt p c g x.1 x.2.1 x.2.2)

theorem embedSlice_inj : Function.Injective (embedSlice p) := by
  intro x y h
  have h1 := embVU_inj p (congrArg Prod.fst h)
  have h2 := congrArg Prod.snd h
  exact Prod.ext h1 h2

theorem simpleApt_inj (c:P p) (g:R p→P p→P p) :
    Function.Injective (simpleApt p c g) :=
  (embedSlice_inj p).comp (simplePt_inj p c g)

theorem count_simple (c:P p) (g:R p→P p→P p) (f:H p) (t:U p) :
    countPhase p (sliceTile p (simpleSet p c g)) f t =
      (Finset.univ.filter (fun x:R p×P p×P p => phase p (simpleApt p c g x) f=t)).card := by
  classical
  unfold countPhase sliceTile simpleSet
  rw [Finset.image_image]
  change ((Finset.univ.image (simpleApt p c g)).filter _).card=_
  have H : (Finset.univ.image (simpleApt p c g)).filter (fun x=>phase p x f=t) =
      (Finset.univ.filter (fun x=>phase p (simpleApt p c g x) f=t)).image (simpleApt p c g) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨a,rfl⟩,h⟩;exact ⟨a,h,rfl⟩
    · rintro ⟨a,ha,rfl⟩;exact ⟨⟨a,rfl⟩,ha⟩
  rw [H,Finset.card_image_of_injective _ (simpleApt_inj p c g)]

theorem embVU_topV (x:P p) : embVU p (topV p x)=shiftU p x := by
  rw [embVU_apply,liftVU,topV,scale_val _ _ _ _ (pow_pos (Fact.out:p.Prime).pos _),Nat.cast_mul,Nat.cast_pow]
  unfold shiftU liftU
  ring

theorem simple_phase (c:P p) (g:R p→P p→P p) (f:H p)
    (hh : redU p f.1+redV p f.2*c=0) (x:R p×P p×P p) :
    phase p (simpleApt p c g x) f =
      embVU p (toV p f.1*liftRV p x.1+f.2*((p:V p)*liftV p x.2.1))+
        shiftU p (redV p f.2*g x.1 x.2.1) := by
  unfold simpleApt
  rw [phase_slice]
  have h : (simplePt p c g x.1 x.2.1 x.2.2).1*toV p f.1+
      (simplePt p c g x.1 x.2.1 x.2.2).2*f.2 =
      (toV p f.1*liftRV p x.1+f.2*((p:V p)*liftV p x.2.1))+
        topV p (redV p f.2*g x.1 x.2.1) := by
    calc
      _ = (toV p f.1*liftRV p x.1+f.2*((p:V p)*liftV p x.2.1))+
          (toV p f.1*topV p x.2.2+f.2*topV p (c*x.2.2+g x.1 x.2.1)) := by
        unfold simplePt;ring
      _ = _ := by
        rw [top_mul_left,top_mul_left,redU_redV,← map_add]
        congr 1
        congr 1
        rw [mul_add,← mul_assoc,← add_assoc,← add_mul,hh,zero_mul,zero_add]
  rw [h,map_add,embVU_topV]

theorem not_both_balanced_move {I α : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]
    (J:Finset I) (hJ:J.Nonempty) (a b:I→α) (t0 t1:α) (hne:t0≠t1)
    (hA:∀ x∈J,a x=t0) (hB:∀ x∈J,b x=t1) (hout:∀ x∉J,a x=b x) :
    ¬ ((Finset.univ.filter (fun x=>a x=t0)).card=(Finset.univ.filter (fun x=>a x=t1)).card ∧
       (Finset.univ.filter (fun x=>b x=t0)).card=(Finset.univ.filter (fun x=>b x=t1)).card) := by
  classical
  let C0 := Finset.univ.filter (fun x=>x∉J ∧ a x=t0)
  let C1 := Finset.univ.filter (fun x=>x∉J ∧ a x=t1)
  have h0 : Finset.univ.filter (fun x=>a x=t0)=J∪C0 := by
    ext x; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,C0]
    by_cases hx:x∈J
    · simp [hx,hA x hx]
    · simp [hx]
  have h1 : Finset.univ.filter (fun x=>a x=t1)=C1 := by
    ext x; simp only [Finset.mem_filter,Finset.mem_univ,true_and,C1]
    by_cases hx:x∈J
    · simp [hx,hA x hx,hne]
    · simp [hx]
  have h2 : Finset.univ.filter (fun x=>b x=t0)=C0 := by
    ext x; simp only [Finset.mem_filter,Finset.mem_univ,true_and,C0]
    by_cases hx:x∈J
    · simp [hx,hB x hx,hne.symm]
    · simp [hx,← hout x hx]
  have h3 : Finset.univ.filter (fun x=>b x=t1)=J∪C1 := by
    ext x; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,C1]
    by_cases hx:x∈J
    · simp [hx,hB x hx]
    · simp [hx,← hout x hx]
  have D0 : Disjoint J C0 := by
    rw [Finset.disjoint_left];intro x hx h;exact (Finset.mem_filter.mp h).2.1 hx
  have D1 : Disjoint J C1 := by
    rw [Finset.disjoint_left];intro x hx h;exact (Finset.mem_filter.mp h).2.1 hx
  intro H
  rw [h0,h1,h2,h3,Finset.card_union_of_disjoint D0,Finset.card_union_of_disjoint D1] at H
  have hpos := Finset.card_pos.mpr hJ
  omega

theorem F1_support (f:H p) (hf:F1 p f) :
    ∃ T:Finset (H p),TilePair p (base p) T ∧ ¬ CycloZero p T f := by
  classical
  let c := -redU p f.1/redV p f.2
  have Hc : redV p f.2*c= -redU p f.1 := by unfold c;rw [mul_comm,div_mul_cancel₀ _ hf.1]
  have hc : c≠1 := by
    intro he
    rw [he,mul_one] at Hc
    apply hf.2
    rw [Hc,add_neg_cancel]
  let g0:R p→P p→P p:=fun _ _=>0
  let g1:R p→P p→P p:=fun a t=>if a=0∧t=0 then 1 else 0
  by_contra H
  push_neg at H
  have z0 := H _ (tile_simple p c hc g0)
  have z1 := H _ (tile_simple p c hc g1)
  let J := Finset.univ.filter (fun x:R p×P p×P p=> x.1=0∧x.2.1=0)
  have hJ:J.Nonempty := ⟨(0,0,0),by simp [J]⟩
  have hn : shiftU p (redV p f.2)≠0 := by
    rw [← shiftHom_apply]
    exact fun h => hf.1 (shiftHom_inj p (h.trans (map_zero _).symm))
  have hh : redU p f.1+redV p f.2*c=0 := by rw [Hc,add_neg_cancel]
  have Ha : ∀ x∈J,phase p (simpleApt p c g0 x) f=0 := by
    intro x hx
    have Hx := (Finset.mem_filter.mp hx).2
    rw [simple_phase p c g0 f hh]
    simp [Hx.1,Hx.2,g0,liftRV,liftV,shiftU,liftU]
  have Hb : ∀ x∈J,phase p (simpleApt p c g1 x) f=shiftU p (redV p f.2) := by
    intro x hx
    have Hx := (Finset.mem_filter.mp hx).2
    rw [simple_phase p c g1 f hh]
    simp [Hx.1,Hx.2,g1,liftRV,liftV]
  have Ho : ∀ x∉J,phase p (simpleApt p c g0 x) f=phase p (simpleApt p c g1 x) f := by
    intro x hx
    have Hx : ¬ (x.1=0∧x.2.1=0) := by simpa [J] using hx
    rw [simple_phase p c g0 f hh,simple_phase p c g1 f hh]
    simp [g0,g1,Hx]
  have K0 := z0 0 (redV p f.2)
  have K1 := z1 0 (redV p f.2)
  rw [zero_add,count_simple,count_simple] at K0 K1
  exact not_both_balanced_move J hJ _ _ 0 _ (Ne.symm hn) Ha Hb Ho ⟨K0,K1⟩

#print axioms F1_support
end UniversalFuglede
