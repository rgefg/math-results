import UniversalPrimitive
import UniversalDiagonalTile

namespace UniversalFuglede
variable (p : ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

abbrev I := P p × P p × P p
def bp (i : I p) : H p := basePoint p i.1 i.2.1 i.2.2

theorem base_card : (base p).card=p^3 := by
  classical
  rw [base,Finset.card_image_of_injective _ (basePoint_inj p),Finset.card_univ]
  simp [Fintype.card_prod,ZMod.card,pow_succ,Nat.mul_assoc]

theorem count_param (f : H p) (t : U p) :
    countPhase p (base p) f t = (Finset.univ.filter (fun i : I p => phase p (bp p i) f=t)).card := by
  classical
  unfold countPhase base
  rw [Finset.filter_image,Finset.card_image_of_injective _ (basePoint_inj p)]
  rfl

theorem zero_of_perm (f : H p)
    (hp : ∀ c : P p, ∃ e : Equiv.Perm (I p),
      ∀ i : I p, phase p (bp p (e i)) f=phase p (bp p i) f+shiftHom p c) :
    CycloZero p (base p) f := by
  classical
  intro t c
  obtain ⟨e,he⟩ := hp c
  rw [← shiftHom_apply p c,count_param,count_param]
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he,h]⟩
  · intro a ha b hb h
    exact e.injective h
  · intro b hb
    have h := (Finset.mem_filter.mp hb).2
    refine ⟨e.symm b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply b⟩
    have h' := he (e.symm b)
    rw [e.apply_symm_apply,h] at h'
    exact add_right_cancel h'.symm

theorem embVU_mul (x y : V p) :
    embVU p (x*y)=(p:U p)*liftVU p x*liftVU p y := by
  rw [← toV_liftVU p x,← toV_liftVU p y,← map_mul,embVU_toV]
  rw [toV_liftVU,toV_liftVU]
  ring

theorem phase_emb (x f : H p) :
    phase p x f=x.1*f.1+embVU p (x.2*f.2) := by
  rw [embVU_mul]; rfl

theorem embVU_top (x : P p) : embVU p (topV p x)=shiftHom p x := by
  rw [topV_apply,← toV_liftU p x,← Nat.cast_pow,← map_natCast (toV p),← map_mul,
    embVU_toV,shiftHom_apply,shiftU,Nat.cast_pow]
  ring

theorem embVU_embV (w : R p) : embVU p (embV p w) = embU p w := by
  rw [embV_apply,← map_natCast (toV p) p,← map_natCast (toV p) w.val,← map_mul,embVU_toV,embU_apply]
  ring

theorem shift_mul (a : P p) (x : U p) :
    shiftHom p a*x=shiftHom p (a*redU p x) := by
  rw [shiftHom_apply,shiftHom_apply,shiftU]
  calc
    _ = (p:U p)^3*(liftU p a*x) := by ring
    _ = _ := by rw [cube_red,map_mul,redU_lift]

theorem Y_red (i j : P p) : redU p (Ydigits p i j : U p)=j := by
  simp [Ydigits,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,ZMod.natCast_zmod_val]

theorem phase_base_expand (f : H p) (i j k : P p) :
    phase p (basePoint p i j k) f =
      Xi p i*f.1 + (p:U p)*((si p i:U p)*f.1+liftVU p f.2)*(Ydigits p i j:U p)
        + shiftHom p (((di p i:P p)*redU p f.1+redV p f.2)*k) := by
  rw [phase_emb]
  unfold basePoint
  simp only [map_add,add_mul]
  have he1 : embVU p ((Ydigits p i j:V p)*f.2) =
      (p:U p)*(Ydigits p i j:U p)*liftVU p f.2 := by
    rw [← toV_liftVU p f.2,← map_natCast (toV p),← map_mul,embVU_toV]
    rw [toV_liftVU]
    ring
  have he2 : embVU p ((p:V p)^2*liftV p k*f.2) =
      (p:U p)^3*liftU p k*liftVU p f.2 := by
    rw [← toV_liftVU p f.2,← toV_liftU p k,← map_natCast (toV p),← map_pow,← map_mul,← map_mul,embVU_toV]
    rw [toV_liftVU]
    ring
  rw [he1,he2]
  have he : (p:U p)^3*(di p i:U p)*liftU p k*f.1+(p:U p)^3*liftU p k*liftVU p f.2 =
      shiftHom p (((di p i:P p)*redU p f.1+redV p f.2)*k) := by
    calc
      _ = (p:U p)^3*(((di p i:U p)*f.1+liftVU p f.2)*liftU p k) := by ring
      _ = _ := by rw [cube_red,shiftHom_apply,map_mul,map_add,map_mul,map_natCast,redU_liftVU,redU_lift]
  conv_rhs => rw [← map_add,← add_mul,← he]
  ring

def Kcoef (f : H p) (i : P p) : P p := (di p i:P p)*redU p f.1+redV p f.2

theorem phase_k (f : H p) (i j k s : P p) :
    phase p (basePoint p i j (k+s)) f =
    phase p (basePoint p i j k) f+shiftHom p (Kcoef p f i*s) := by
  simp only [phase_base_expand,Kcoef,mul_add,map_add]
  abel

theorem phase_j (f : H p) (i j k s d : P p)
    (hd : (p:U p)*((si p i:U p)*f.1+liftVU p f.2)=shiftHom p d) :
    phase p (basePoint p i (j+s) k) f =
      phase p (basePoint p i j k) f+shiftHom p (d*s) := by
  rw [phase_base_expand,phase_base_expand,hd,shift_mul,shift_mul,Y_red,Y_red,mul_add,map_add]
  abel

theorem zero_rows (f : H p)
    (h : ∀ i : P p, Kcoef p f i≠0 ∨ ∃ d : P p, d≠0 ∧
      (p:U p)*((si p i:U p)*f.1+liftVU p f.2)=shiftHom p d) :
    CycloZero p (base p) f := by
  classical
  apply zero_of_perm p f
  intro c
  let step (i : P p) : P p × P p :=
    if hi : Kcoef p f i≠0 then (0,c/Kcoef p f i)
    else (c/Classical.choose ((h i).resolve_left hi),0)
  let e : Equiv.Perm (I p) := Equiv.prodCongrRight (fun i => Equiv.addRight (step i))
  refine ⟨e,?_⟩
  rintro ⟨i,j,k⟩
  change phase p (basePoint p i (j+(step i).1) (k+(step i).2)) f =
      phase p (basePoint p i j k) f+shiftHom p c
  dsimp [step]
  by_cases H : Kcoef p f i≠0
  · simp only [dif_pos H,Prod.fst,Prod.snd,add_zero]
    rw [phase_k,mul_comm (Kcoef p f i),div_mul_cancel₀ _ H]
  · simp only [dif_neg H,Prod.fst,Prod.snd,add_zero]
    rw [phase_j p f i j k _ _ (Classical.choose_spec ((h i).resolve_left H)).2]
    rw [mul_comm,div_mul_cancel₀ _ (Classical.choose_spec ((h i).resolve_left H)).1]

theorem F1_zero (f : H p) (hf : F1 p f) : CycloZero p (base p) f := by
  apply zero_rows p f
  intro i
  left
  by_cases hi : i=0
  · simpa [Kcoef,di,hi] using hf.1
  · simpa [Kcoef,di,hi] using hf.2

theorem F0_zero (f : H p) (hf : F0 p f) : CycloZero p (base p) f := by
  obtain ⟨hu,hz,hne⟩ := hf
  let z := f.2+(p:V p)*toV p f.1
  have hv : redV p f.2=0 := by
    have h := congrArg (red p) hz
    simpa [ZMod.natCast_self] using h
  obtain ⟨d,hd⟩ := spec_digitV p z
  have he : z=topV p d := by simpa [show toRV p z=0 from hz,liftRV] using hd
  have hneD : d≠0 := by
    intro h
    apply hne
    change z=0
    rw [he,h,map_zero]
  apply zero_rows p f
  intro i
  by_cases hi : i=0
  · right
    use d,hneD
    subst i
    rw [show si p 0=p by simp [si]]
    have hx : (p:U p)*((p:U p)*f.1+liftVU p f.2)=embVU p z := by
      rw [← embVU_toV, map_add,map_mul,map_natCast,toV_liftVU]
      dsimp [z]; congr 1; ring
    rw [hx,he,embVU_top]
  · left
    simp [Kcoef,di,hi,hv,hu]

theorem Fminus_zero (f : H p) (hf : Fminus p f) : CycloZero p (base p) f := by
  obtain ⟨hu,hv⟩ := hf
  apply zero_rows p f
  intro i
  by_cases hi : i=0
  · left
    simp [hi,Kcoef,di,hv,redV_beta,redV_toV,hu]
  · right
    use (-i)*redU p f.1
    refine ⟨mul_ne_zero (neg_ne_zero.mpr hi) hu,?_⟩
    have hEq : (p:U p)*((si p i:U p)*f.1+liftVU p f.2)=
        (p:U p)*(((si p i:U p)+(p:U p)^2-2*(p:U p)-1)*f.1) := by
      calc
        _ = embVU p (toV p ((si p i:U p)*f.1+liftVU p f.2)) := (embVU_toV p _).symm
        _ = embVU p (toV p (((si p i:U p)+(p:U p)^2-2*(p:U p)-1)*f.1)) := by
          congr 1
          simp [hv,beta,map_ofNat]
          ring
        _ = _ := embVU_toV p _
    rw [hEq]
    have hlt : i.val≤p-1 := by have h := ZMod.val_lt i; omega
    have hsi : ((si p i:U p)+(p:U p)^2-2*(p:U p)-1) = (p:U p)^2*((p:U p)-liftU p i) := by
      simp only [si,if_neg hi,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
        liftU,Nat.cast_sub hlt,Nat.cast_sub (show 1≤p from (Fact.out : p.Prime).pos)]
      ring
    rw [hsi]
    calc
      _ = (p:U p)^3*(((p:U p)-liftU p i)*f.1) := by ring
      _ = _ := by rw [cube_red,shiftHom_apply,map_mul,map_sub,map_natCast,ZMod.natCast_self,redU_lift,zero_sub]

theorem F3_zero (f : H p) (hf : F3 p f) : CycloZero p (base p) f := by
  obtain ⟨c,w,hc,hw,hx,hy⟩ := hf
  have hphase (i j k : P p) :
      phase p (basePoint p i j k) f =
      embU p w*liftU p j + shiftHom p ((c-red p w)*i+red p w*j) := by
    rw [phase_base_expand,hx,hy]
    have hK : (di p i:P p)*redU p (shiftU p c)+redV p ((p:V p)*liftRV p w)=0 := by
      rw [← shiftHom_apply,redU_shiftHom]
      simp [ZMod.natCast_self]
    rw [hK,zero_mul,map_zero,add_zero]
    have hsi : (p:U p)*((si p i:U p)*shiftU p c)=0 := by
      unfold shiftU
      calc _=(p:U p)^4*((si p i:U p)*liftU p c) := by ring
           _=0 := by rw [p_four_zero,zero_mul]
    have hxi : Xi p i*shiftU p c=shiftHom p (c*i) := by
      rw [← shiftHom_apply,mul_comm,shift_mul,redU_Xi]
    rw [mul_add,hsi,zero_add,hxi,← embVU_apply,liftRV,← embV_apply,embVU_embV]
    have Hy : (Ydigits p i j:U p)= liftU p j+(p:U p)*liftU p (j-i) := by
      simp [Ydigits,liftU,Nat.cast_add,Nat.cast_mul]
    rw [Hy,mul_add]
    have he : embU p w*((p:U p)*liftU p (j-i))=shiftHom p (red p w*(j-i)) := by
      rw [embU_apply]
      calc _=(p:U p)^3*((w.val:U p)*liftU p (j-i)) := by ring
           _=_ := by rw [cube_red,shiftHom_apply,map_mul,redU_lift]; congr 1
                     rw [map_natCast,red,ZMod.castHom_apply,ZMod.cast_eq_val]
    rw [he,add_comm (shiftHom p (c*i)),add_assoc,← map_add]
    congr 2
    ring
  apply zero_of_perm p f
  intro t
  let e : Equiv.Perm (I p) := Equiv.prodCongr (Equiv.addRight (t/(c-red p w))) (Equiv.refl _)
  refine ⟨e,?_⟩
  rintro ⟨i,j,k⟩
  change phase p (basePoint p (i+t/(c-red p w)) j k) f=_
  change phase p (basePoint p (i+t/(c-red p w)) j k) f=
    phase p (basePoint p i j k) f+shiftHom p t
  rw [hphase,hphase,mul_add,mul_comm (c-red p w) (t/(c-red p w)),div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hw))]
  rw [show (c-red p w)*i+t+red p w*j=((c-red p w)*i+red p w*j)+t by abel,map_add]
  abel


theorem embVU_injective : Function.Injective (embVU p) :=
  scale_inj _ _ _ _ (Fact.out : p.Prime).pos

theorem topV_mul (c : P p) (v : V p) : topV p c*v=topV p (c*redV p v) := by
  apply embVU_injective p
  rw [embVU_mul,← embVU_apply,embVU_top,embVU_top,shift_mul,redU_liftVU]

theorem mul_top_exists (v : V p) (hv : v≠0) (c : P p) : ∃ h : V p, h*v=topV p c := by
  by_cases hz : redV p v=0
  · obtain ⟨w,hw⟩ := embV_range p v hz
    by_cases hW : red p w=0
    · obtain ⟨d,hd⟩ := red_zero_repr p w hW
      have he : v=topV p d := by rw [← hw,hd,embV_top]
      have hn : d≠0 := by intro hd0; apply hv; rw [he,hd0,map_zero]
      use liftV p (c/d)
      rw [he,mul_comm,topV_mul,redV_liftV,mul_comm d,div_mul_cancel₀ _ hn]
    · use (p:V p)*liftV p (c/red p w)
      rw [← hw,embV_apply]
      calc
        _ = topV p (c/red p w)*(w.val:V p) := by rw [topV_apply]; ring
        _ = _ := by rw [topV_mul,show redV p (w.val:V p)=red p w by
          rw [map_natCast,red,ZMod.castHom_apply,ZMod.cast_eq_val],div_mul_cancel₀ _ hW]
  · use topV p (c/redV p v)
    rw [topV_mul,div_mul_cancel₀ _ hz]

theorem Fv_zero (f : H p) (hf : Fv p f) : CycloZero p (base p) f := by
  classical
  apply zero_of_perm p f
  intro c
  obtain ⟨h,hh⟩ := mul_top_exists p f.2 hf.2 c
  let eY : I p ≃ V p := Equiv.ofBijective _ (base_y_bijective p)
  let e : Equiv.Perm (I p) := eY.trans ((Equiv.addRight h).trans eY.symm)
  have he (i : I p) : (bp p (e i)).2 = (bp p i).2+h :=
    eY.apply_symm_apply (eY i+h)
  refine ⟨e,?_⟩
  intro i
  rw [phase_emb,phase_emb,hf.1,mul_zero,mul_zero,zero_add,zero_add,he,add_mul,map_add,hh,embVU_top]

theorem phase_F2 (f x : H p) (w : R p)
    (hx : f.1=(p:U p)^2*liftRU p w) (hy : f.2=-(p:V p)*liftRV p w) :
    phase p x f=embVU p ((-(p:V p)*liftRV p w)*linProj p 1 x) := by
  rw [phase_emb,hx,hy,linProj,one_mul,mul_sub,map_sub]
  have h1 : embVU p ((-(p:V p)*liftRV p w)*x.2)=embVU p (x.2*(-(p:V p)*liftRV p w)) := by ring_nf
  rw [h1]
  have h2 : embVU p ((-(p:V p)*liftRV p w)*toV p x.1)=
      -(p:U p)^2*liftRU p w*x.1 := by
    calc
      _ = embVU p (toV p (-(p:U p)*liftRU p w*x.1)) := by simp
      _ = _ := by rw [embVU_toV]; ring
  rw [h2]
  ring

theorem F2_zero (f : H p) (hf : F2 p f) : CycloZero p (base p) f := by
  classical
  obtain ⟨w,hw,hx,hy⟩ := hf
  apply zero_of_perm p f
  intro c
  let d := -c/red p w
  let eL : I p ≃ V p := Equiv.ofBijective _ (diag_proj_bijective p)
  let e : Equiv.Perm (I p) := eL.trans ((Equiv.addRight ((p:V p)*liftV p d)).trans eL.symm)
  have he (i : I p) : linProj p 1 (bp p (e i))=linProj p 1 (bp p i)+(p:V p)*liftV p d :=
    eL.apply_symm_apply (eL i+(p:V p)*liftV p d)
  refine ⟨e,?_⟩
  intro i
  rw [phase_F2 p f _ w hx hy,phase_F2 p f _ w hx hy,he,mul_add,map_add]
  congr 1
  have ht : (-(p:V p)*liftRV p w)*((p:V p)*liftV p d) =
      topV p (-d)*(w.val:V p) := by
    rw [map_neg,topV_apply,liftRV,liftV]
    ring
  rw [ht,topV_mul,embVU_top]
  congr 1
  have hd : redV p (w.val:V p)=red p w := by
    rw [map_natCast,red,ZMod.castHom_apply,ZMod.cast_eq_val]
  rw [hd,neg_mul]
  dsimp [d]
  rw [div_mul_cancel₀ _ hw,neg_neg]

theorem F_zero (f : H p) (hf : F p f) : CycloZero p (base p) f := by
  rcases hf with hf|hf|hf|hf|hf|hf
  · exact F1_zero p f hf
  · exact Fv_zero p f hf
  · exact F0_zero p f hf
  · exact Fminus_zero p f hf
  · exact F2_zero p f hf
  · exact F3_zero p f hf

#print axioms F_zero
end UniversalFuglede
