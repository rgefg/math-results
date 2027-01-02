import DCheck

open Set Metric Elliptic
open scoped RealInnerProductSpace Classical
noncomputable section
namespace Independent

abbrev UnitS (n : ℕ) := sphere (0 : Rn n) 1
variable {n m : ℕ}
def opposite (x y : UnitS n) : Prop := (x : Rn n) = - (y : Rn n)
abbrev Lines (n : ℕ) := Quot (@opposite n)
abbrev line (x : UnitS n) : Lines n := Quot.mk _ x

theorem obstruct (g : Lines n → Rn m) (hc : Continuous g)
    (hp : 0 < diam (range g))
    (ho : ∀ x y : UnitS n, ⟪(x : Rn n),(y : Rn n)⟫ = 0 →
      dist (g (line x)) (g (line y)) = diam (range g)) :
    n * (n + 1) ≤ 2 * (m + 1) := by
  have hline : Continuous (@line n) := continuous_quot_mk
  have hi : range (g ∘ line) = range g := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨line x,rfl⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := Quot.exists_rep x
      exact ⟨x,rfl⟩
  have hv : Bornology.IsBounded (range g) := hi ▸ (isCompact_range (hc.comp hline)).isBounded
  let f (x : Rn n) := if p : x ∈ UnitS n then g (line ⟨x,p⟩) else 0
  have hf (x : Rn n) (hx : ‖x‖ = 1) :
      f x = g (line ⟨x, by simp [UnitS,mem_sphere,hx]⟩) := dif_pos (by simp [UnitS,mem_sphere,hx])
  apply Realizable.bound
  refine ⟨f,diam (range g),hp,?_,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    have he : (UnitS n).restrict f = g ∘ line := by
      ext1 x
      exact dif_pos x.property
    rw [he]
    exact hc.comp hline
  · intro x hx
    rw [hf x hx,hf (-x) (by simpa)]
    apply congrArg g
    exact Quot.sound (show opposite _ _ from rfl)
  · intro x hx y hy
    rw [hf x hx,hf y hy]
    exact dist_le_diam_of_mem hv (mem_range_self _) (mem_range_self _)
  · intro x hx y hy h
    rw [hf x hx,hf y hy]
    exact ho _ _ h
#print axioms obstruct

open Module Elliptic.Upper
set_option maxHeartbeats 1400000

def Exact (n m : ℕ) : Prop :=
  ∃ g : Lines n → Rn m, Continuous g ∧
    ∀ x y : UnitS n, ⟪(x : Rn n),(y : Rn n)⟫ = 0 ↔
      dist (g (line x)) (g (line y)) = diam (range g)

lemma unitNorm (x : UnitS n) : ‖(x : Rn n)‖ = 1 := by
  simpa only [UnitS,mem_sphere,dist_zero_right] using x.property

def coord (i : Fin n) : UnitS n :=
  ⟨EuclideanSpace.single i (1:ℝ),by simp [UnitS,mem_sphere]⟩

theorem exactLines (hn : 2 ≤ n) :
    IsLeast {m : ℕ | Exact n m} (n*(n+1)/2 - 1) := by
  let i := (⟨0,by omega⟩ : Fin n)
  let j := (⟨1,by omega⟩ : Fin n)
  constructor
  · let T := (Submodule.span ℝ {axis n})ᗮ
    have hT : n*(n+1)/2 - 1 = finrank ℝ T := by
      have ha : axis n ≠ 0 := by
        intro h
        have he : axis n (.inl i) = 0 := by rw [h];rfl
        exact one_ne_zero he
      have e := (Submodule.span ℝ {axis n}).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton ha] at e
      change 1 + finrank ℝ T = _ at e
      have hc : 2 * finrank ℝ (Upper.Sym n) = n*(n+1) := by
        simpa [Upper.Sym] using Upper.card n
      omega
    rw [hT]
    let πT := T.orthogonalProjection
    let L := (stdOrthonormalBasis ℝ T).repr
    let z := fun x : UnitS n => L (πT (pack x.val))
    have hz : Continuous z := L.continuous.comp
      (πT.continuous.comp ((packCont n).comp continuous_subtype_val))
    have hz' : ∀ x y : UnitS n, opposite x y → z x = z y := by
      intro x y h
      unfold z
      rw [show x.val = -y.val from h,packNeg]
    let g : Lines n → Rn (finrank ℝ T) := Quot.lift z hz'
    have hg : Continuous g := continuous_quot_lift hz' hz
    have he (x y : UnitS n) : dist (g (line x)) (g (line y)) ^ 2 =
        2 - 2 * ⟪x.val,y.val⟫^2 := by
      have hxy : pack x.val - pack y.val ∈ T := by
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
          (by rw [inner_sub_right,axis_inner,axis_inner,unitNorm x,unitNorm y,sub_self])
      change dist (L (πT (pack x.val))) (L (πT (pack y.val))) ^ 2 = _
      have hproj : (πT (pack x.val - pack y.val) : Upper.Sym n) =
          pack x.val - pack y.val := Submodule.orthogonalProjection_eq_self_iff.mpr hxy
      rw [L.isometry.dist_eq,dist_eq_norm,← map_sub,Submodule.coe_norm,hproj,
          norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq (pack y.val),
          pack_inner, pack_inner, pack_inner,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
          unitNorm x,unitNorm y]
      ring
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hd : diam (range g) = Real.sqrt 2 := by
      apply le_antisymm
      · apply diam_le_of_forall_dist_le (Real.sqrt_nonneg 2)
        rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
        obtain ⟨x,rfl⟩ := Quot.exists_rep a
        obtain ⟨y,rfl⟩ := Quot.exists_rep b
        change dist (g (line x)) (g (line y)) ≤ _
        nlinarith [he x y,Real.sqrt_nonneg 2,sq_nonneg ⟪x.val,y.val⟫]
      · have hy := he (coord i) (coord j)
        have hne : i ≠ j := by simp [i,j]
        have hzero : ⟪(coord i).val,(coord j).val⟫ = 0 := by
          simp [coord,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,hne]
        rw [hzero] at hy
        have hp : dist (g (line (coord i))) (g (line (coord j))) = Real.sqrt 2 := by
          nlinarith [Real.sqrt_nonneg 2,dist_nonneg (x:=g (line (coord i))) (y:=g (line (coord j)))]
        rw [← hp]
        exact dist_le_diam_of_mem (isCompact_range hg).isBounded
          ⟨line (coord i),rfl⟩ ⟨line (coord j),rfl⟩
    refine ⟨g,hg,?_⟩
    intro x y
    rw [hd]
    have h := he x y
    constructor
    · intro hz
      rw [hz] at h
      nlinarith [Real.sqrt_nonneg 2,dist_nonneg (x:=g (line x)) (y:=g (line y))]
    · intro eq
      rw [eq,hs] at h
      nlinarith
  · rintro m ⟨g,hc,ho⟩
    have hp : 0 < diam (range g) := by
      apply lt_of_le_of_ne diam_nonneg
      intro e
      have ha := (ho (coord i) (coord i)).mpr (by rw [dist_self,e])
      rw [real_inner_self_eq_norm_sq,unitNorm] at ha
      norm_num at ha
    have := obstruct g hc hp (fun x y => (ho x y).mp)
    omega
#print axioms exactLines
end Independent
