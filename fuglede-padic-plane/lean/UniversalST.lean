import UniversalPlacement

open scoped BigOperators
namespace UniversalFuglede
variable (p L : ℕ) [Fact p.Prime] [NeZero L]
local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

/-- A spectral family of the base, including a prescribed difference if it
belongs to the forbidden set. -/
theorem family_or_default (f : H p) :
    ∃ C : Finset (H p), FFamily p C ∧ 0∈C ∧ (F p f → f∈C) := by
  classical
  by_cases h : F p f
  · obtain ⟨C,hC,h0,hf⟩ := family_all p f h
    exact ⟨C,hC,h0,fun _ => hf⟩
  · have hf : Fv p ((0,1):H p) := by
      haveI : Fact (1<p^3) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (by decide)⟩
      simp [Fv]
    obtain ⟨C,hC,h0,h1⟩ := family_Fv p (0,1) hf
    exact ⟨C,hC,h0,fun he => (h he).elim⟩

noncomputable def layerInput (l : LayerId L) : H p :=
  (hIndex p).symm ⟨l.val % hcN p,Nat.mod_lt _ (hcN_pos p)⟩

theorem layerInput_surj (hL : hcN p≤L) : Function.Surjective (layerInput p L) := by
  intro f
  let i := hIndex p f
  have hi : i.val < L := lt_of_lt_of_le i.isLt hL
  use (i.val:LayerId L)
  have he : (⟨((i.val:LayerId L).val % hcN p),Nat.mod_lt _ (hcN_pos p)⟩ : Fin (hcN p)) = i := by
    apply Fin.ext
    change (i.val:LayerId L).val % hcN p=i.val
    rw [ZMod.val_natCast_of_lt hi,Nat.mod_eq_of_lt i.isLt]
  unfold layerInput
  rw [he]
  exact (hIndex p).symm_apply_apply f

theorem marker_width_lt (hL : 16*width (marksN p)+20<L) : hcN p≤L := by
  have h : marksN p≤width (marksN p) := by
    unfold width
    nlinarith
  change 4*hcN p≤width (marksN p) at h
  omega

def STLayerProperties (T : LayerId L → Finset (H p)) : Prop :=
  (∀ l, FFamily p (T l) ∧ reps p L l∈T l) ∧
  (∀ f : H p, F p f → ∃ l, ∃ x∈T l, ∃ y∈T l, x-y=f)

theorem exists_STLayers (hL : 16*width (marksN p)+20<L) :
    ∃ T : LayerId L → Finset (H p), STLayerProperties p L T := by
  classical
  let C (f : H p) : Finset (H p) := Classical.choose (family_or_default p f)
  have HC (f : H p) : FFamily p (C f) ∧ 0∈C f ∧ (F p f → f∈C f) :=
    Classical.choose_spec (family_or_default p f)
  let T (l : LayerId L) : Finset (H p) := (C (layerInput p L l)).image (fun x=>x+reps p L l)
  refine ⟨T,⟨?_,?_⟩⟩
  · intro l
    refine ⟨⟨?_,?_⟩,?_⟩
    · dsimp [T]
      rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
      exact (HC _).1.1
    · intro x hx y hy hxy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      have he : a+reps p L l-(b+reps p L l)=a-b := by abel
      rw [he]
      exact (HC _).1.2 a ha b hb (fun h => hxy (congrArg (·+reps p L l) h))
    · apply Finset.mem_image.mpr
      exact ⟨0,(HC _).2.1,zero_add _⟩
  · intro f hf
    obtain ⟨l,hl⟩ := layerInput_surj p L (marker_width_lt p L hL) f
    refine ⟨l,f+reps p L l,?_,reps p L l,?_,by abel⟩
    · exact Finset.mem_image.mpr ⟨f,by rw [hl]; exact (HC f).2.2 hf,rfl⟩
    · exact Finset.mem_image.mpr ⟨0,(HC _).2.1,zero_add _⟩

theorem STLayer_card (T : LayerId L → Finset (H p)) (h : STLayerProperties p L T) :
    (layerSet p L T).card=L*p^3 := by
  rw [layerSet_card]
  simp only [(h.1 _).1.1,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  simp

theorem STLayer_cover (T : LayerId L → Finset (H p)) (h : STLayerProperties p L T)
    (hL : 16*width (marksN p)+20<L) (z : G p L) (hz : layerIndex p L z.1≠0) :
    ∃ a∈layerSet p L T, ∃ b∈layerSet p L T, a-b=z := by
  obtain ⟨m,n,he⟩ := representative_cover p L hL z hz
  refine ⟨layerPt p L m (reps p L m),?_,layerPt p L n (reps p L n),?_,he⟩
  · exact (layerSet_mem p L T _).2 ⟨m,reps p L m,(h.1 m).2,rfl⟩
  · exact (layerSet_mem p L T _).2 ⟨n,reps p L n,(h.1 n).2,rfl⟩

theorem layer_sub_same (l : LayerId L) (x y : H p) :
    layerPt p L l x-layerPt p L l y=embH p L (x-y) := by
  apply Prod.ext
  · change embL p L x.1+(l.val:ZG p L)-(embL p L y.1+(l.val:ZG p L))=embL p L (x.1-y.1)
    rw [map_sub]; abel
  · rfl

theorem STLayer_F_cover (T : LayerId L → Finset (H p)) (h : STLayerProperties p L T)
    (f : H p) (hf : F p f) :
    ∃ a∈layerSet p L T, ∃ b∈layerSet p L T, a-b=embH p L f := by
  obtain ⟨l,x,hx,y,hy,he⟩ := h.2 f hf
  refine ⟨layerPt p L l x,(layerSet_mem p L T _).2 ⟨l,x,hx,rfl⟩,
     layerPt p L l y,(layerSet_mem p L T _).2 ⟨l,y,hy,rfl⟩,?_⟩
  rw [layer_sub_same,he]

def STTilePairG (A C : Finset (G p L)) : Prop :=
  Function.Bijective (fun x : (↑A : Set (G p L)) × (↑C : Set (G p L)) => x.1.val+x.2.val)

theorem tiled_no_shared_diff (A C : Finset (G p L)) (h : STTilePairG p L A C)
    (a a' c c' : G p L) (ha : a∈A) (ha' : a'∈A) (hc : c∈C) (hc' : c'∈C)
    (he : a-a'=c-c') : c=c' := by
  have hs : a+c'=a'+c := by linear_combination he
  have hq := h.1 (a₁:=(⟨a,ha⟩,⟨c',hc'⟩)) (a₂:=(⟨a',ha'⟩,⟨c,hc⟩)) hs
  exact (congrArg (fun x : (↑A : Set (G p L)) × (↑C : Set (G p L)) => x.2.val) hq).symm

theorem STLayer_nontile (T : LayerId L → Finset (H p)) (h : STLayerProperties p L T)
    (hL : 16*width (marksN p)+20<L) (C : Finset (G p L)) :
    ¬ STTilePairG p L (layerSet p L T) C := by
  classical
  intro ht
  have hc : C.card=p^4 := by
    have he := Fintype.card_congr (Equiv.ofBijective _ ht)
    have hh : (layerSet p L T).card*C.card=(p^4*L)*p^3 := by
      simpa [Fintype.card_prod,Fintype.card_coe,ZMod.card] using he
    rw [STLayer_card p L T h] at hh
    have H : (L*p^3)*C.card=(L*p^3)*p^4 := by rw [hh]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (NeZero.pos L) (Nat.pow_pos (Fact.out : p.Prime).pos)) H
  have hpos : 0<C.card := by rw [hc]; exact Nat.pow_pos (Fact.out : p.Prime).pos
  obtain ⟨c0,hc0⟩ := Finset.card_pos.mp hpos
  let l0 := layerIndex p L c0.1
  have hl (c : G p L) (hC : c∈C) : layerIndex p L c.1=l0 := by
    by_contra hn
    have H : layerIndex p L (c-c0).1≠0 := by
      change layerIndex p L (c.1-c0.1)≠0
      rw [map_sub,sub_ne_zero]; exact hn
    obtain ⟨a,ha,b,hb,he⟩ := STLayer_cover p L T h hL (c-c0) H
    apply hn
    rw [tiled_no_shared_diff p L _ _ ht a b c c0 ha hb hC hc0 he]
  let P : Finset (H p) := Finset.univ.filter (fun x=>layerPt p L l0 x∈C)
  have hp (x : H p) : x∈P ↔ layerPt p L l0 x∈C := by simp [P]
  have heC : P.image (layerPt p L l0)=C := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact (hp x).1 hx
    · intro hz
      obtain ⟨⟨l,x⟩,he⟩ := (layerPt_bijective p L).2 z
      change layerPt p L l x=z at he
      have hll : l=l0 := by
        have H := hl z hz
        rwa [← he,layerIndex_layerPt] at H
      subst l
      exact Finset.mem_image.mpr ⟨x,(hp x).2 (by rwa [he]),he⟩
  have hpCard : P.card=p^4 := by
    rw [← hc,← heC,Finset.card_image_of_injective]
    intro x y he
    exact congrArg Prod.snd (layerPt_inj p L (a₁:=(l0,x)) (a₂:=(l0,y)) he)
  apply no_large_diff_free p P hpCard
  intro x hx y hy hxy hf
  obtain ⟨a,ha,b,hb,he⟩ := STLayer_F_cover p L T h (x-y) hf
  have hDiff : a-b=layerPt p L l0 x-layerPt p L l0 y := by rwa [layer_sub_same]
  apply hxy
  have hh := tiled_no_shared_diff p L _ _ ht a b (layerPt p L l0 x) (layerPt p L l0 y)
    ha hb ((hp x).1 hx) ((hp y).1 hy) hDiff
  exact congrArg Prod.snd (layerPt_inj p L (a₁:=(l0,x)) (a₂:=(l0,y)) hh)

variable {K : Type*} [Field K] [CharZero K]

def charRestrict (χ : PrimChar (p^4*L) K) : PrimChar (p^4) K where
  eval := χ.eval ∘ embL p L
  map_zero := by simp [Function.comp_apply,χ.map_zero]
  map_add := by simp [Function.comp_apply,map_add,χ.map_add]
  injective := χ.injective.comp (embL_inj p L)

def layerChar (χ : PrimChar (p^4*L) K) : PrimChar L K where
  eval := χ.eval ∘ freqShift p L
  map_zero := by simp [Function.comp_apply,χ.map_zero]
  map_add := by simp [Function.comp_apply,map_add,χ.map_add]
  injective := χ.injective.comp (freqShift_inj p L)

def charSumG (χ : PrimChar (p^4*L) K) (A : Finset (G p L)) (f : G p L) : K :=
  ∑ x∈A, χ.eval (phaseG p L x f)

def CharSpectrumG (χ : PrimChar (p^4*L) K) (A B : Finset (G p L)) : Prop :=
    A.card=B.card ∧ ∀ x∈B, ∀ y∈B, x≠y → charSumG p L χ A (x-y)=0

theorem charSumG_layer (χ : PrimChar (p^4*L) K) (T : LayerId L → Finset (H p)) (f : G p L) :
    charSumG p L χ (layerSet p L T) f =
      ∑ l : LayerId L, charSum p (charRestrict p L χ) (T l) (projH p L f)*χ.eval ((l.val:ZG p L)*f.1) := by
  classical
  unfold charSumG layerSet
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_image]
    · unfold charSum
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [phaseG_layer,χ.map_add]
      rfl
    · intro x hx y hy he
      exact congrArg Prod.snd (layerPt_inj p L (a₁:=(l,x)) (a₂:=(l,y)) he)
  · intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro y hi hj
    obtain ⟨u,hu,he⟩:=Finset.mem_image.mp hi
    obtain ⟨v,hv,hf⟩:=Finset.mem_image.mp hj
    exact hne (congrArg Prod.fst (layerPt_inj p L (a₁:=(i,u)) (a₂:=(j,v)) (he.trans hf.symm)))

theorem freqShift_mul_val (l t : LayerId L) :
    (l.val:ZG p L)*freqShift p L t=freqShift p L (l*t) := by
  rw [freqShift,scale_apply,scale_apply]
  have he : (l.val:ZG p L)*((p^4:ℕ):ZG p L)*(t.val:ZG p L) =
      ((p^4:ℕ):ZG p L)*(↑(l.val*t.val):ZG p L) := by push_cast;ring
  rw [← mul_assoc,he,ZMod.val_mul,← Nat.cast_mul,← Nat.cast_mul]
  apply (ZMod.eq_iff_modEq_nat _).2
  change p^4*(l.val*t.val)%(p^4*L)=p^4*((l.val*t.val)%L)%(p^4*L)
  rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mod_mod]

theorem STLayer_spectral (χ : PrimChar (p^4*L) K)
    (T : LayerId L → Finset (H p)) (h : STLayerProperties p L T) :
    CharSpectrumG p L χ (layerSet p L T) (freqSet p L (base p)) := by
  classical
  refine ⟨by rw [freqSet_card,base_card,STLayer_card p L T h],?_⟩
  intro x hx y hy hne
  obtain ⟨t,b,hb,rfl⟩ := (freqSet_mem p L (base p) x).1 hx
  obtain ⟨s,b',hb',rfl⟩ := (freqSet_mem p L (base p) y).1 hy
  rw [charSumG_layer,projH_sub,projH_freqPt,projH_freqPt]
  by_cases he : b=b'
  · subst b'
    have ht : t≠s := fun e => hne (congrArg (fun u=>freqPt p L u b) e)
    have hf : (freqPt p L t b-freqPt p L s b).1=freqShift p L (t-s) := by
      change liftUnit p L b.1+freqShift p L t-(liftUnit p L b.1+freqShift p L s)=_
      rw [map_sub];abel
    rw [sub_self,hf]
    have H (l : LayerId L) : charSum p (charRestrict p L χ) (T l) 0=((p^3:ℕ):K) := by
      rw [charSum_zero_freq,(h.1 l).1.1]
    simp only [H,freqShift_mul_val]
    rw [← Finset.mul_sum]
    have hz : (∑ l : LayerId L,χ.eval (freqShift p L (l*(t-s))))=0 := by
      apply char_sum_zero_of_shift (layerChar p L χ) (fun l => l*(t-s)) (t-s) (sub_ne_zero.mpr ht) (Equiv.addRight 1)
      intro l
      change (l+1)*(t-s)=l*(t-s)+(t-s)
      ring
    rw [hz,mul_zero]
  · apply Finset.sum_eq_zero
    intro l _
    have hspec := family_common_spectrum p (charRestrict p L χ) (T l) (h.1 l).1
    rw [hspec.2 b hb b' hb' he,zero_mul]

/-- Actual finite rank-two spectral/non-tiling counterexamples for every
prime, with independently defined witness sets that are spectral under
every injective cyclic character over a characteristic-zero field. -/
theorem universal_ranktwo_ST :
    ∃ k : ℕ, let L := p^k
      ∃ A B : Finset (G p L),
        A.card=L*p^3 ∧ B.card=L*p^3 ∧
        (∀ (K : Type) [Field K] [CharZero K] (χ : PrimChar (p^4*L) K),
          CharSpectrumG p L χ A B) ∧
        (∀ C : Finset (G p L), ¬ STTilePairG p L A C) := by
  let k := 16*width (marksN p)+20
  let L := p^k
  haveI : NeZero L := ⟨pow_ne_zero _ (Fact.out:p.Prime).ne_zero⟩
  have hL : 16*width (marksN p)+20<L := Nat.lt_pow_self (Fact.out:p.Prime).one_lt
  obtain ⟨T,hT⟩ := exists_STLayers p L hL
  refine ⟨k,layerSet p L T,freqSet p L (base p),STLayer_card p L T hT,?_,?_,?_⟩
  · rw [freqSet_card,base_card]
  · intro K _ _ χ
    exact STLayer_spectral p L χ T hT
  · intro C
    exact STLayer_nontile p L T hT hL C

#print axioms universal_ranktwo_ST
end UniversalFuglede
