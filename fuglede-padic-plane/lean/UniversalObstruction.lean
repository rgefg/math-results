import UniversalDigits
import Mathlib.Tactic.LinearCombination

namespace UniversalFuglede
variable (p : ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

theorem shiftU_ne_zero (c : P p) (hc : c ≠ 0) : shiftU p c ≠ 0 := by
  let E := scaleHom p (p^3) (p^4) (by ring)
  have hE := scale_inj p (p^3) (p^4) (by ring) (Nat.pow_pos (Fact.out : p.Prime).pos)
  have h (x : P p) : E x = shiftU p x := by
    dsimp [E,shiftU,liftU]
    rw [scale_apply,Nat.cast_pow]
  intro hz
  apply hc
  apply hE
  rw [h,hz,map_zero]

theorem embV_mul_p (x : R p) : embV p ((p:R p)*x) = (p:V p)*embV p x := by
  rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]

theorem embV_mul_two (x : R p) : embV p (2*x) = 2*embV p x := by
  simp only [two_mul,map_add]

theorem curve_lines (y : U p → V p) (hy0 : y 0 = 0)
    (Hd : ∀ u u', u≠u' → ¬ F p (u-u',y u-y u')) :
    (∀ u, redV p (y u)=0) ∨ (∀ u, redV p (y u) = -redU p u) := by
  classical
  have h (u : U p) : redV p (y u)=0 ∨ redU p u + redV p (y u)=0 := by
    by_cases hu : u=0
    · left
      simp [hu,hy0]
    · have H := Hd u 0 hu
      simp [hy0] at H
      by_contra! hn
      apply H
      exact Or.inl hn
  by_cases H0 : ∀ u, redV p (y u)=0
  · exact Or.inl H0
  · push_neg at H0
    obtain ⟨u,hu⟩ := H0
    right
    intro v
    rcases h v with hv | hv
    · have huv : u≠v := by intro H; subst v; exact hu hv
      have H := Hd u v huv
      have hu' := (h u).resolve_left hu
      have hv' : redU p v=0 := by
        by_contra Hn
        apply H
        apply Or.inl
        change (redV p (y u-y v)≠0 ∧ redU p (u-v)+redV p (y u-y v)≠0)
        rw [map_sub,map_sub,hv,sub_zero]
        refine ⟨hu,?_⟩
        intro Hz
        apply Hn
        have hz : redU p u + redV p (y u) - redU p v = 0 := by linear_combination Hz
        rw [hu',zero_sub,neg_eq_zero] at hz
        exact hz
      simp [hv,hv']
    · exact eq_neg_of_add_eq_zero_right hv

theorem no_curve_slope (y : U p → V p) (s : Bool)
    (Hl : ∀ u, redV p (y u) = if s then -redU p u else 0)
    (Hd : ∀ u u', u≠u' → ¬ F p (u-u',y u-y u')) : False := by
  classical
  let d : V p := if s then -1 else 0
  have Hr (u : U p) : redV p (y u - d*toV p u)=0 := by
    rw [map_sub,map_mul,redV_toV,Hl]
    cases s <;> simp [d]
  let f (u : U p) : R p := Classical.choose (embV_range p (y u-d*toV p u) (Hr u))
  have Hf (u : U p) : embV p (f u) = y u-d*toV p u :=
    Classical.choose_spec (embV_range p (y u-d*toV p u) (Hr u))
  have Hy (u : U p) : y u = d*toV p u + embV p (f u) := by
    rw [Hf]
    abel
  have HyDiff (u u' : U p) :
      y u-y u' = d*toV p (u-u') + embV p (f u-f u') := by
    rw [Hy u,Hy u',map_sub,map_sub,mul_sub]
    abel
  have Hfs (u : U p) (c : P p) :
      red p (f (u+shiftU p c)) = red p (f u)+c := by
    by_cases hc : c=0
    · subst c
      simp [shiftU,liftU]
    · have hu : u+shiftU p c ≠ u := by
        intro h
        apply shiftU_ne_zero p c hc
        exact add_left_cancel (h.trans (add_zero u).symm)
      let w := f (u+shiftU p c)-f u
      have hx : (u+shiftU p c)-u = shiftU p c := by abel
      have hv : y (u+shiftU p c)-y u=embV p w := by
        rw [HyDiff,hx,toV_shift,mul_zero,zero_add]
      by_contra hn
      apply Hd (u+shiftU p c) u hu
      right; right; right; right; right
      refine ⟨c,w,hc,?_,hx,?_⟩
      · intro h
        apply hn
        change red p (f (u+shiftU p c)-f u)=c at h
        rw [map_sub] at h
        exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)
      · rw [hv,embV_apply,liftRV]
  let g (u : U p) := f u + (if s then 2-(p:R p) else 1)*toR p u
  let D : R p := if s then (p:R p)-1 else -1
  apply no_graph_obstruction p g D
  · cases s <;> simp [D,ZMod.natCast_self]
  · intro u c
    simp only [g,map_add,map_mul,toR_shift,add_zero,Hfs]
    abel
  · cases s
    · left
      intro u u' hU hR
      by_contra hg
      have hu : u ≠ u' := fun h => hU (congrArg (redU p) h)
      have hex : embV p (g u-g u') = y u-y u' + (p:V p)*toV p (u-u') := by
        simp only [g,Bool.false_eq_true,if_false,one_mul]
        rw [HyDiff,show d=0 by rfl,zero_mul,zero_add]
        have h : f u+toR p u-(f u'+toR p u')= (f u-f u')+toR p (u-u') := by
          rw [map_sub]; abel
        rw [h,map_add,embV_toR]
      apply Hd u u' hu
      right; right; left
      refine ⟨by simpa [map_sub,sub_ne_zero] using hU, ?_, ?_⟩
      · change toRV p (y u-y u' + (p:V p)*toV p (u-u')) = 0
        rw [← hex,embV_red,map_sub,hR,sub_self,lift]
        simp
      · change y u-y u' + (p:V p)*toV p (u-u') ≠ 0
        rw [← hex]
        intro ho
        apply hg
        apply sub_eq_zero.mp
        apply embV_inj p
        simpa using ho
    · right
      intro u u' hU hg
      have hu : u≠u' := fun h => hU (congrArg (redU p) h)
      have he : f u-f u' = ((p:R p)-2)*toR p (u-u') := by
        change f u + (2-(p:R p))*toR p u = f u'+(2-(p:R p))*toR p u' at hg
        rw [map_sub]
        linear_combination hg
      apply Hd u u' hu
      right; right; right; left
      refine ⟨by simpa [map_sub,sub_ne_zero] using hU,?_⟩
      change y u-y u'=beta p*toV p (u-u')
      rw [HyDiff,show d=(-1:V p) by rfl,he,sub_mul]
      simp only [map_sub,embV_mul_p,embV_mul_two,embV_toR,beta]
      ring
  · intro b b' c c' hbb Hq
    let w := (lift p b+(p:R p)*lift p c)-(lift p b'+(p:R p)*lift p c')
    have hw : red p w ≠ 0 := by
      simp [w,red_digit,sub_ne_zero,hbb]
    have hdU : blockU p b c-blockU p b' c'=embU p w := by
      dsimp [w]
      rw [map_sub,embU_digit,embU_digit]
    have hUD : blockU p b c≠blockU p b' c' := by
      intro h
      rw [h,sub_self] at hdU
      have hzero : w=0 := embU_inj p (by simpa using hdU.symm)
      simp [hzero] at hw
    have he : f (blockU p b c)-f (blockU p b' c') = D*w := by
      simpa [g,toR_block] using Hq
    apply Hd (blockU p b c) (blockU p b' c') hUD
    right; right; right; right; left
    refine ⟨w,hw,?_,?_⟩
    · simpa [embU_apply,liftRU] using hdU
    · change y (blockU p b c)-y (blockU p b' c') = -(p:V p)*liftRV p w
      rw [HyDiff,hdU,toV_embU,he]
      cases s
      · change 0*embV p ((p:R p)*w) + embV p ((-1)*w) = -(p:V p)*liftRV p w
        simp only [zero_mul,zero_add,neg_one_mul,map_neg,embV_apply,liftRV]
        ring
      · change (-1)*embV p ((p:R p)*w) + embV p (((p:R p)-1)*w) = -(p:V p)*liftRV p w
        rw [sub_mul,one_mul,map_sub,neg_one_mul,embV_apply p w,liftRV]
        ring

/-- No graph of size p⁴ can avoid the selected forbidden differences. -/
theorem no_curve (y : U p → V p) (hy0 : y 0=0)
    (Hd : ∀ u u', u≠u' → ¬ F p (u-u',y u-y u')) : False := by
  rcases curve_lines p y hy0 Hd with h | h
  · exact no_curve_slope p y false (by simpa using h) Hd
  · exact no_curve_slope p y true (by simpa using h) Hd

/-- No p⁴-element subset of the actual rank-two group avoids F. -/
theorem no_large_diff_free (A : Finset (H p)) (hc : A.card = p^4)
    (hd : HasDiffProperty p A) : False := by
  classical
  let f : (↑A : Set (H p)) → U p := fun x => x.val.1
  have hi : Function.Injective f := by
    intro x y h
    by_contra hn
    have hx : x.val≠y.val := fun he => hn (Subtype.ext he)
    apply hd x.val x.property y.val y.property hx
    right; left
    change x.val.1-y.val.1=0 ∧ x.val.2-y.val.2≠0
    change x.val.1=y.val.1 at h
    refine ⟨sub_eq_zero.mpr h,?_⟩
    intro he
    apply hx
    exact Prod.ext h (sub_eq_zero.mp he)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hi,by simpa [Fintype.card_coe,ZMod.card] using hc⟩)
  let y (u : U p) : V p := (e.symm u).val.2 - (e.symm 0).val.2
  apply no_curve p y (sub_self _)
  intro u u' hu
  have hx : (e.symm u).val ≠ (e.symm u').val := fun h => hu (e.symm.injective (Subtype.ext h))
  have he (u : U p) : (e.symm u).val.1=u := e.apply_symm_apply u
  have H := hd (e.symm u).val (e.symm u).property (e.symm u').val (e.symm u').property hx
  have hdiff : (e.symm u).val-(e.symm u').val=(u-u',y u-y u') := by
    ext
    · exact congrArg₂ (·-·) (he u) (he u')
    · dsimp [y]; abel
  rwa [hdiff] at H

#print axioms no_large_diff_free
end UniversalFuglede
