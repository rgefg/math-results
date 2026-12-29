import DPre
open MeasureTheory Filter Set Topology Metric Module
open scoped RealInnerProductSpace Classical ENNReal
noncomputable section
namespace Elliptic
set_option maxHeartbeats 900000
abbrev B := ZMod 2
@[simp] theorem twice (x : B) : x + x = 0 := by
  rw [← two_mul, show (2:B) = 0 by decide, zero_mul]
abbrev Co (X : Type) := List X → B
variable {X Y : Type}
def d (f : Co X) : Co X
  | [] => 0
  | a::l => f l + d (fun t => f (a::t)) l
@[simp] lemma d0 (f : Co X) : d f [] = 0 := rfl
@[simp] lemma d1 (f : Co X) (a : X) (l : List X) :
    d f (a::l) = f l + d (fun t => f (a::t)) l := rfl

lemma dAdd (f g : Co X) (l : List X) : d (fun t => f t + g t) l = d f l + d g l := by
  induction l generalizing f g with
  | nil => simp
  | cons a l ih =>
    rw [d1, d1, d1, ih (fun t => f (a::t)) (fun t => g (a::t))]
    abel

lemma dd (f : Co X) (l : List X) : d (d f) l = 0 := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    rw [d1]
    simp only [d1, dAdd, ih, add_zero, twice]

lemma dMap (p : X → Y) (f : Co Y) (l : List X) :
    d (fun t => f (t.map p)) l = d f (l.map p) := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, d1, d1, ← ih (fun t => f (p a :: t))]
    rfl

lemma dcongr {l : List X} {f g : Co X}
    (h : ∀ t : List X, t.length + 1 = l.length → (∀ x ∈ t, x ∈ l) → f t = g t) :
    d f l = d g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [d1,d1,h l rfl (fun _ hx => List.mem_cons_of_mem _ hx)]
    congr 1
    apply ih
    intro t ht hs
    exact h (a::t) (by simp [ht]) (by simp; aesop)
lemma dzero {l : List X} {f : Co X}
    (h : ∀ t : List X, t.length + 1 = l.length → (∀ x ∈ t, x ∈ l) → f t = 0) :
    d f l = 0 := by
  have hz (u : List X) : d (fun _ => (0 : B)) u = 0 := by
    induction u with
    | nil => rfl
    | cons a u ih => rw [d1,zero_add];exact ih
  exact (dcongr (g:=fun _ => 0) h).trans (hz l)

def pr (p q : X → Y) (f : Co Y) : Co X
  | [] => 0
  | a::l => f (p a::q a::l.map q) + pr p q (fun t => f (p a::t)) l
@[simp] lemma pr0 (p q : X → Y) (f : Co Y) : pr p q f [] = 0 := rfl
@[simp] lemma pr1 (p q : X → Y) (f : Co Y) (a : X) (l : List X) :
    pr p q f (a::l) = f (p a::q a::l.map q) + pr p q (fun t => f (p a::t)) l := rfl
lemma prAdd (p q : X → Y) (f g : Co Y) (l : List X) :
    pr p q (fun t => f t + g t) l = pr p q f l + pr p q g l := by
  induction l generalizing f g with
  | nil => simp
  | cons a l ih =>
    rw [pr1,pr1,pr1,ih (fun t => f (p a::t)) (fun t => g (p a::t))]
    abel

lemma prism (p q : X → Y) (f : Co Y) (l : List X) :
    d (pr p q f) l + pr p q (d f) l = f (l.map p) + f (l.map q) := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    let F : Co Y := fun t => f (p a::t)
    have eq : (fun t => d f (p a::t)) = (fun t => f t + d F t) := rfl
    rw [d1,pr1 p q (d f),eq,prAdd]
    rw [show (fun t => pr p q f (a::t)) =
       (fun t => F (q a:: t.map q) + pr p q F t) from rfl,dAdd,
       dMap q (fun t => F (q a :: t))]
    rw [List.map_cons,List.map_cons,d1 f]
    change pr p q f l + (d (fun t => F (q a::t)) (l.map q) + d (pr p q F) l) +
       (f (q a :: l.map q) + d F (q a::l.map q) + (pr p q f l + pr p q (d F) l)) =
       F (l.map p) + f (q a :: l.map q)
    rw [d1, show F (l.map p) = d (pr p q F) l + pr p q (d F) l + F (l.map q) by
      rw [ih F,add_assoc,twice,add_zero]]
    have hc : ∀ u v : B, u + (u + v) = v := fun u v => by rw [← add_assoc,twice,zero_add]
    simp only [add_assoc,add_left_comm,add_comm,twice,hc,zero_add,add_zero]

lemma pr_zero (p q : X → Y) (l : List X) (f : Co Y)
    (h : ∀ t : List Y, t.length = l.length + 1 →
      (∀ y ∈ t, ∃ x ∈ l, y = p x ∨ y = q x) → f t = 0) :
    pr p q f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [pr1, h _ (by simp), zero_add]
    · apply ih
      intro t ht hs
      apply h
      · simp [ht]
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨a,by simp,.inl rfl⟩
      obtain ⟨x,hx,e⟩ := hs y hy
      exact ⟨x,List.mem_cons_of_mem _ hx,e⟩
    · intro y hy
      simp only [List.mem_cons,List.mem_map] at hy
      rcases hy with rfl|rfl|⟨x,hx,rfl⟩
      · exact ⟨a,by simp,.inl rfl⟩
      · exact ⟨a,by simp,.inr rfl⟩
      · exact ⟨x,List.mem_cons_of_mem _ hx,.inr rfl⟩

def symmC [Neg X] (f : Co X) : Co X :=
  fun l => f l + f (l.map Neg.neg)

def flags (s : ℕ → X → B) : ℕ → Co X
  | 0 => fun _ => 1
  | n+1 => fun l => match l with
    | [] => 0
    | a::_ => s n a * d (flags s n) l

def inside (A : Set X) (l : List X) := ∀ x ∈ l, x ∈ A

lemma flagsFlip [AddCommGroup X] (A : Set X) (s : ℕ → X → B)
    (hs : ∀ i x, x ∈ A → s i x + s i (-x) = 1)
    (n : ℕ) (l : List X) (h : inside A l) :
    d (flags s n) l = d (flags s n) (l.map Neg.neg) := by
  induction n generalizing l with
  | zero => rw [← dMap];rfl
  | succ n ih =>
    have a : d (fun t => flags s (n+1) t + flags s (n+1) (t.map Neg.neg)) l =
        d (d (flags s n)) l := by
      apply dcongr
      intro t _ ht
      cases t with
      | nil => simp [flags]
      | cons x t =>
        have hh : inside A (x::t) := fun z hz => h z (ht z hz)
        simp only [flags,List.map_cons]
        rw [← List.map_cons,← ih _ hh,← add_mul,hs n x (hh x (by simp)),one_mul]
    rw [dAdd, dMap,dd] at a
    exact add_right_cancel (a.trans (twice _).symm)

lemma flagsSym [AddCommGroup X] (A : Set X) (s : ℕ → X → B)
    (hs : ∀ i x, x ∈ A → s i x + s i (-x) = 1)
    (n : ℕ) (l : List X) (h : inside A l) :
    symmC (flags s (n+1)) l = d (flags s n) l := by
  cases l with
  | nil => simp [flags,symmC]
  | cons a l =>
    simp only [symmC,flags,List.map_cons]
    rw [← List.map_cons,← flagsFlip A s hs n _ h,← add_mul,hs n a (h a (by simp)),one_mul]

lemma dSym [AddCommGroup X] (f : Co X) (l : List X) :
    d (symmC f) l = d f l + d f (l.map Neg.neg) := by
  unfold symmC
  rw [dAdd,dMap]

def Fine [MetricSpace X] (A : Set X) (ε : ℝ) (l : List X) : Prop :=
  inside A l ∧ ∀ x ∈ l, ∀ y ∈ l, dist x y < ε

lemma Fine.mono [MetricSpace X] {A : Set X} {ε : ℝ} {l t : List X} (h : Fine A ε l)
    (ht : ∀ x ∈ t, x ∈ l) : Fine A ε t :=
  ⟨fun x hx => h.1 x (ht x hx), fun x hx y hy => h.2 x (ht x hx) y (ht y hy)⟩

lemma dflags_sign (s : ℕ → X → B) (n : ℕ) (l : List X) (i : ℕ) (hi : i < n)
    (c : B) (hc : ∀ x ∈ l, s i x = c) : d (flags s n) l = 0 := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    by_cases e : i = n
    · subst i
      have q : d (flags s (n+1)) l = d (fun t => c * d (flags s n) t) l := by
        apply dcongr
        intro t _ ht
        cases t with
        | nil => simp [flags]
        | cons a t => simp only [flags,hc a (ht a (by simp))]
      have cm (f : Co X) (u : List X) : d (fun t => c * f t) u = c * d f u := by
        induction u generalizing f with
        | nil => simp
        | cons a t j => rw [d1,d1,mul_add,j (fun t => f (a::t))]
      rw [q,cm,dd,mul_zero]
    apply dzero
    intro t _ ht
    cases t with
    | nil => rfl
    | cons a t => simp only [flags,ih (a::t) (by omega) (fun x hx => hc x (ht x hx)),mul_zero]

def cob [MetricSpace X] (A : Set X) (m : ℕ) (F : Co X) : Prop :=
  ∃ (g : Co X) (ε : ℝ), 0 < ε ∧ ∀ l : List X, l.length = m → Fine A ε l → d g l = F l

lemma cobStep [MetricSpace X] [MetricSpace Y] {A : Set X} {T : Set Y}
    {m : ℕ} {F : Co Y} {δ : ℝ}
    (h : ∀ l : List Y, l.length = m+1 → Fine T δ l → d F l = 0)
    (p q : X → Y) {b : ℝ} (hb : 0 < b)
    (hpq : ∀ x ∈ A, ∀ y ∈ A, dist x y < b →
      ∀ u, (u = p x ∨ u = q x) → ∀ v, (v = p y ∨ v = q y) → dist u v < δ)
    (hmem : ∀ x ∈ A, p x ∈ T ∧ q x ∈ T)
    (hp : cob A m (fun t => F (t.map p))) : cob A m (fun t => F (t.map q)) := by
  obtain ⟨g,ε,hε,hg⟩ := hp
  refine ⟨fun t => g t + pr p q F t, min ε b, lt_min hε hb, ?_⟩
  intro l hl hfin
  have hz : pr p q (d F) l = 0 := by
    apply pr_zero
    intro t ht hs
    apply h t (ht.trans (by rw [hl]))
    constructor
    · intro u hu
      obtain ⟨x,hx,hx'⟩ := hs u hu
      rcases hx' with rfl|rfl
      · exact (hmem x (hfin.1 x hx)).1
      · exact (hmem x (hfin.1 x hx)).2
    intro u hu v hv
    obtain ⟨x,hx,ex⟩ := hs u hu
    obtain ⟨y,hy,ey⟩ := hs v hv
    exact hpq x (hfin.1 x hx) y (hfin.1 y hy) (lt_min_iff.mp (hfin.2 x hx y hy)).2 u ex v ey
  have he := prism p q F l
  rw [hz,add_zero] at he
  rw [dAdd,hg l hl ⟨hfin.1, fun x hx y hy => (lt_min_iff.mp (hfin.2 x hx y hy)).1⟩,he,
    ← add_assoc,twice,zero_add]

theorem cone [MetricSpace X] {A T : Set X} (hA : IsCompact A)
    {m : ℕ} {F : Co X} {δ : ℝ} (hd : 0 < δ)
    (h : ∀ l : List X, l.length = m+1 → Fine T δ l → d F l = 0)
    (b : X) (hb : b ∈ T) (p : ℝ → X → X)
    (hc : Continuous (fun z : ℝ × X => p z.1 z.2))
    (hp0 : ∀ x, p 0 x = b) (hp1 : ∀ x, p 1 x = x)
    (hp : ∀ t, ∀ x ∈ A, p t x ∈ T) : cob A m F := by
  have hu := (isCompact_Icc (a := (0:ℝ)) (b := 1) |>.prod hA).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨r,hr,hr'⟩ := Metric.uniformContinuousOn_iff.mp hu δ hd
  have step (t s : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (hts : dist t s < r)
      (hh : cob A m (fun l => F (l.map (p t)))) : cob A m (fun l => F (l.map (p s))) := by
    refine cobStep h (p t) (p s) hr ?_ (fun x hx => ⟨hp _ _ hx,hp _ _ hx⟩) hh
    intro x hx y hy hxy u hu' v hv'
    rcases hu' with rfl|rfl <;> rcases hv' with rfl|rfl
    · exact hr' (t,x) ⟨ht,hx⟩ (t,y) ⟨ht,hy⟩ (by simpa [Prod.dist_eq] using And.intro hr hxy)
    · exact hr' (t,x) ⟨ht,hx⟩ (s,y) ⟨hs,hy⟩ (by simpa [Prod.dist_eq] using And.intro hts hxy)
    · exact hr' (s,x) ⟨hs,hx⟩ (t,y) ⟨ht,hy⟩ (by simpa [Prod.dist_eq,dist_comm s t] using And.intro hts hxy)
    · exact hr' (s,x) ⟨hs,hx⟩ (s,y) ⟨hs,hy⟩ (by simpa [Prod.dist_eq] using And.intro hr hxy)
  have init : cob A m (fun l => F (l.map (p 0))) := by
    refine ⟨fun t => F (b :: t.map (p 0)),δ,hd,?_⟩
    intro l hl _
    rw [dMap (p 0) (fun t => F (b::t))]
    have eq : ∀ x ∈ b :: l.map (p 0), x = b := by
      intro x hx
      rcases List.mem_cons.mp hx with hx|hx
      · exact hx
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      exact hp0 _
    have hz := h (b :: l.map (p 0)) (by simp [hl]) ⟨fun x hx => (eq _ hx).symm ▸ hb,
      fun x hx y hy => by rw [eq x hx,eq y hy,dist_self];exact hd⟩
    rw [d1,add_comm] at hz
    exact add_right_cancel (hz.trans (twice _).symm)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hr
  let t (j : ℕ) : ℝ := j / ((n:ℝ)+1)
  have mem (j) (hj : j ≤ n + 1) : t j ∈ Icc (0:ℝ) 1 := by
    exact ⟨by unfold t; positivity, (div_le_one (by positivity : (0:ℝ)<n+1)).mpr (by exact_mod_cast hj)⟩
  have all (j) (hj : j ≤ n+1) : cob A m (fun l => F (l.map (p (t j)))) := by
    induction j with
    | zero => simpa [t] using init
    | succ j ih =>
      refine step _ _ (mem j (by omega)) (mem _ hj) ?_ (ih (by omega))
      rw [dist_comm, Real.dist_eq]
      simp only [t,Nat.cast_succ, ← sub_div,add_sub_cancel_left,abs_of_pos (by positivity : 0 < (1:ℝ)/(n+1))]
      exact hn
  have done := all (n+1) le_rfl
  have et : t (n+1) = 1 := by simp [t,div_self (by positivity : (n:ℝ)+1 ≠ 0)]
  rw [et,show p 1 = id from funext hp1] at done
  simpa using done
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def Sph (W : Submodule ℝ E) : Set E := {x | x ∈ W ∧ ‖x‖ = 1}
lemma compactS (W : Submodule ℝ E) : IsCompact (Sph W) := by
  have e : Sph W = sphere (0:E) 1 ∩ (W : Set E) := by
    ext; simp [Sph,dist_zero_right,and_comm]
  rw [e]
  exact (isCompact_sphere _ _).inter_right W.closed_of_finiteDimensional

lemma pointS (W : Submodule ℝ E) (hw : 0 < finrank ℝ W) : (Sph W).Nonempty := by
  letI := finrank_pos_iff.mp hw
  obtain ⟨z,hz⟩ := exists_ne (0:W)
  have h : (z:E) ≠ 0 := fun h => hz (Subtype.ext h)
  exact ⟨‖(z:E)‖⁻¹ • (z:E), W.smul_mem _ z.property, by
     rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

lemma secFin (W : Submodule ℝ E) {z : E} (hz : z ∈ Sph W) :
    1 + finrank ℝ ((Submodule.span ℝ {z})ᗮ ⊓ W : Submodule ℝ E) = finrank ℝ W := by
  have ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz.2];norm_num)
  have e : Submodule.span ℝ {z} ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz.1)
  simpa [finrank_span_singleton ne] using Submodule.finrank_add_inf_finrank_orthogonal e

lemma secCone (W : Submodule ℝ E) {b : E} (hb : b ∈ Sph W)
    {m : ℕ} {F : Co E} {δ : ℝ} (hd : 0 < δ)
    (h : ∀ l : List E, l.length = m+1 → Fine (Sph W) δ l → d F l = 0) :
    cob (Sph ((Submodule.span ℝ {b})ᗮ ⊓ W)) m F := by
  let p (t : ℝ) (x : E) := Real.sin (t*(Real.pi/2)) • x + Real.cos (t*(Real.pi/2)) • b
  apply cone (compactS _) hd h b hb p
  · unfold p;fun_prop
  · intro x;simp [p]
  · intro x;simp [p]
  intro t x hx
  refine ⟨W.add_mem (W.smul_mem _ hx.1.2) (W.smul_mem _ hb.1), ?_⟩
  have hi := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx.1.1
  have e : ‖p t x‖ ^ 2 = 1 := by
    unfold p
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_comm,hi,
      norm_smul,norm_smul,hx.2,hb.2,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs]
    linarith [Real.sin_sq_add_cos_sq (t*(Real.pi/2))]
  nlinarith [norm_nonneg (p t x)]

lemma Fine.neg {W : Submodule ℝ E} {ε : ℝ} {l : List E} (h : Fine (Sph W) ε l) :
    Fine (Sph W) ε (l.map Neg.neg) := by
  constructor
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact ⟨W.neg_mem (h.1 _ hz).1, by rw [norm_neg,(h.1 _ hz).2]⟩
  intro x hx y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
  simpa using h.2 z hz w hw

def adj (s : ℕ → E → B) (n : ℕ) (G : Co E) : Co E :=
  fun t => flags s n t + symmC G t

lemma adjust (W : Submodule ℝ E) (s : ℕ → E → B)
    (hs : ∀ i x, x ∈ Sph W → s i x + s i (-x) = 1)
    (n : ℕ) (l : List E) (hl : inside (Sph W) l) (G : Co E) :
    symmC (adj s (n+1) G) l = d (flags s n) l := by
  rw [← flagsSym _ s hs _ _ hl]
  simp only [symmC,adj,List.map_map,Function.comp_def,neg_neg,show (fun x : E => x) = id from rfl,List.map_id]
  have hc : ∀ u v : B, u + (u + v) = v := fun u v => by rw [← add_assoc,twice,zero_add]
  simp only [add_assoc,add_left_comm,add_comm,twice,hc,zero_add,add_zero]

theorem parity (n : ℕ) (s : ℕ → E → B) (W : Submodule ℝ E) (hw : finrank ℝ W = n+1)
    (hs : ∀ i x, x ∈ Sph W → s i x + s i (-x) = 1)
    (G : Co E) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ l : List E, l.length = n+1 → Fine (Sph W) δ l → d (adj s n G) l = 0) :
    False := by
  induction n generalizing W G δ with
  | zero =>
    obtain ⟨x,hx⟩ := pointS W (by omega)
    have e := h [x] rfl ⟨by intro y hy;simpa [List.mem_singleton.mp hy] using hx,
      by simp [hδ]⟩
    simpa [adj,flags,symmC] using e
  | succ n ih =>
    obtain ⟨b,hb⟩ := pointS W (by omega)
    let U := (Submodule.span ℝ {b})ᗮ ⊓ W
    have hf : finrank ℝ U = n+1 := by
      have ht := secFin _ hb
      unfold U
      omega
    have inc : Sph U ⊆ Sph W := fun x hx => ⟨hx.1.2,hx.2⟩
    obtain ⟨Q,r,hr,hq⟩ := secCone W hb hδ h
    refine ih U hf (fun i x hx => hs i x (inc hx)) Q hr ?_
    intro l hl he
    unfold adj
    rw [dAdd,dSym,hq l hl he,hq _ (by simpa using hl) he.neg]
    change d (flags s n) l + symmC (adj s (n+1) G) l = 0
    rw [adjust W s hs n l (fun x hx => inc (he.1 x hx)) G,twice]
#print axioms parity


def bits (u : ℝ) (x : E) : B :=
  if 0 < u then 1 else if u < 0 then 0 else if WellOrderingRel x (-x) then 1 else 0

lemma bits_neg (u : ℝ) {x : E} (hx : ‖x‖ = 1) :
    bits u x + bits (-u) (-x) = 1 := by
  rcases lt_trichotomy u 0 with hu|rfl|hu
  · simp [bits,hu,hu.le]
  · have hn : x ≠ -x := by
      intro h
      have hz : (2:ℝ) • x = 0 := by rw [two_smul,show x+x = 0 from eq_neg_iff_add_eq_zero.mp h]
      have hh : x = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
      simp [hh] at hx
    rcases trichotomous_of WellOrderingRel x (-x) with h|h|h
    · simp [bits,h,asymm h]
    · exact (hn h).elim
    · simp [bits,h,asymm h]
  · simp [bits,hu,hu.le]

theorem oddZero (W : Submodule ℝ E) {n : ℕ} (hw : finrank ℝ W = n+1)
    (g : E → Fin n → ℝ) (hg : ContinuousOn g (Sph W))
    (ho : ∀ x ∈ Sph W, g (-x) = -g x) : ∃ x ∈ Sph W, g x = 0 := by
  by_contra! hn
  obtain ⟨u,hu,hu'⟩ := (compactS W).exists_isMinOn (pointS W (by omega)) hg.norm
  have hpos : 0 < ‖g u‖ := norm_pos_iff.mpr (hn _ hu)
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((compactS W).uniformContinuousOn_of_continuous hg) _ hpos
  let s (i : ℕ) (x : E) := bits (if h : i < n then g x ⟨i,h⟩ else 0) x
  have hs : ∀ i x, x ∈ Sph W → s i x + s i (-x) = 1 := by
    intro i x hx
    unfold s
    rw [ho x hx]
    by_cases h : i < n
    · simpa [h] using bits_neg (g x ⟨i,h⟩) hx.2
    · simpa [h] using bits_neg 0 hx.2
  apply parity n s W hw hs (fun _ => 0) hδ
  intro l hl hf
  have e : adj s n (fun _ => 0) = flags s n := by ext; simp [adj,symmC]
  rw [e]
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l (show l ≠ [] by intro hh; simp [hh] at hl)
  have lo : ¬ ‖g x‖ < ‖g u‖ := not_lt.mpr (hu' (hf.1 _ hx))
  rw [pi_norm_lt_iff hpos] at lo
  push_neg at lo
  obtain ⟨i,hi⟩ := lo
  apply dflags_sign s n l i.val i.isLt (s i x)
  intro y hy
  have he := (dist_le_pi_dist _ _ i).trans_lt (hd x (hf.1 _ hx) y (hf.1 _ hy) (hf.2 _ hx _ hy))
  rw [Real.dist_eq,abs_lt] at he
  rw [Real.norm_eq_abs] at hi
  simp only [s,dif_pos i.isLt,Fin.eta]
  rcases le_abs.mp hi with hx'|hx'
  · have a : 0 < g x i := by linarith
    have b : 0 < g y i := by linarith
    simp [bits,a,b]
  · have a : g x i < 0 := by linarith
    have b : g y i < 0 := by linarith
    simp [bits,a,b,not_lt.mpr a.le,not_lt.mpr b.le]
#print axioms oddZero
end Elliptic
