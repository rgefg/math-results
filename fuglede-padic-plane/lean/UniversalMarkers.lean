import UniversalCharacters
import Mathlib.Tactic.IntervalCases

namespace UniversalFuglede

/-- A deterministic spaced-parabola Sidon sequence. -/
def parabola (N i : ℕ) : ℤ := (2*(N:ℤ)^2+1)*(i:ℤ)+(i:ℤ)^2
def width (N : ℕ) : ℕ := (2*N^2+1)*N+N^2

theorem parabola_bound (N i : ℕ) (hi : i<N) :
    0≤parabola N i ∧ parabola N i < (width N:ℤ) := by
  unfold parabola width
  push_cast
  have h : (i:ℤ)<N := by exact_mod_cast hi
  have hi0 : 0≤(i:ℤ) := by positivity
  have hN0 : 0≤(N:ℤ) := by positivity
  constructor
  · positivity
  · nlinarith [mul_pos (show 0<2*(N:ℤ)^2+1 by positivity) (show 0<(N:ℤ)-i by omega),
      mul_pos (show 0<(N:ℤ)-i by omega) (show 0<(N:ℤ)+i by omega)]

theorem parabola_diff_unique (N i j k l : ℕ)
    (hi : i<N) (hj : j<N) (hk : k<N) (hl : l<N) (hij : i≠j)
    (he : parabola N i-parabola N j=parabola N k-parabola N l) :
    i=k ∧ j=l := by
  classical
  let a : ℤ := i
  let b : ℤ := j
  let c : ℤ := k
  let d : ℤ := l
  let n : ℤ := N
  let m : ℤ := 2*n^2+1
  have ha : 0≤a ∧ a<n := ⟨by dsimp [a]; positivity,by dsimp [a,n]; exact_mod_cast hi⟩
  have hb : 0≤b ∧ b<n := ⟨by dsimp [b]; positivity,by dsimp [b,n]; exact_mod_cast hj⟩
  have hc : 0≤c ∧ c<n := ⟨by dsimp [c]; positivity,by dsimp [c,n]; exact_mod_cast hk⟩
  have hd : 0≤d ∧ d<n := ⟨by dsimp [d]; positivity,by dsimp [d,n]; exact_mod_cast hl⟩
  have hm : 0<m := by dsimp [m]; positivity
  have e : m*((a-b)-(c-d)) = c^2-d^2-a^2+b^2 := by
    change m*a+a^2-(m*b+b^2)=m*c+c^2-(m*d+d^2) at he
    linear_combination he
  have hq : -(2*n^2+1) < c^2-d^2-a^2+b^2 ∧ c^2-d^2-a^2+b^2 < 2*n^2+1 := by
    have hA : a^2<n^2 := by nlinarith [mul_pos (show 0<n-a by omega) (show 0<n+a by omega)]
    have hB : b^2<n^2 := by nlinarith [mul_pos (show 0<n-b by omega) (show 0<n+b by omega)]
    have hC : c^2<n^2 := by nlinarith [mul_pos (show 0<n-c by omega) (show 0<n+c by omega)]
    have hD : d^2<n^2 := by nlinarith [mul_pos (show 0<n-d by omega) (show 0<n+d by omega)]
    constructor <;> nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg d]
  have hΔ : a-b=c-d := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hp : a-b-(c-d)≤ -1 := by omega
      have hm' := mul_le_mul_of_nonneg_left hp hm.le
      rw [mul_neg_one,e] at hm'
      dsimp [m] at hm'
      omega
    · have hp : 1≤a-b-(c-d) := by omega
      have hm' := mul_le_mul_of_nonneg_left hp hm.le
      rw [mul_one,e] at hm'
      dsimp [m] at hm'
      omega
  have he' : (a-b)*(a+b)=(c-d)*(c+d) := by
    rw [hΔ,sub_self,mul_zero] at e
    linear_combination e
  have hn : a-b≠0 := by
    intro h
    apply hij
    have he := sub_eq_zero.mp h
    dsimp [a,b] at he
    exact_mod_cast he
  have hs : a+b=c+d := by
    rw [← hΔ] at he'
    exact mul_left_cancel₀ hn he'
  have h1 : a=c := by omega
  have h2 : b=d := by omega
  dsimp [a,b,c,d] at h1 h2
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩

/-- A separated high offset near 3L/4 cannot produce equal wrapped differences
except when both base differences agree. -/
theorem separation (L T W delta q e : ℤ)
    (hL : 16*W+20<L) (hW : 0≤W)
    (hT : 3*L-9≤4*T ∧ 4*T≤3*L)
    (hd : -2≤delta ∧ delta≤2) (hq : -1≤q ∧ q≤1)
    (he : -2*W<e ∧ e<2*W) (hEq : e+T*delta=L*q) :
    e=0 := by
  obtain ⟨hd1,hd2⟩:=hd
  obtain ⟨hq1,hq2⟩:=hq
  interval_cases delta <;> interval_cases q <;> omega

def markFlag (N i : ℕ) : ℤ := if i < N/2 then 0 else 1
def markerInt (N L i : ℕ) : ℤ :=
    parabola N i + (3*((L:ℤ)/4))*markFlag N i
def marker (N L : ℕ) (i : Fin N) : ZMod L := (markerInt N L i.val:ZMod L)

theorem flag_bounds (N i : ℕ) : 0≤markFlag N i ∧ markFlag N i≤1 := by
  unfold markFlag
  split <;> omega

theorem mark_bounds (N L i : ℕ) (hi : i<N) (hL : 16*width N+20<L) :
    0≤markerInt N L i ∧ markerInt N L i<L := by
  have hb := parabola_bound N i hi
  have hL' : 16*(width N:ℤ)+20<(L:ℤ) := by exact_mod_cast hL
  unfold markerInt markFlag
  split <;> omega

theorem marker_val (N L : ℕ) [NeZero L] (hL : 16*width N+20<L) (i : Fin N) :
    ((marker N L i).val:ℤ)=markerInt N L i.val := by
  rw [marker,ZMod.val_intCast,Int.emod_eq_of_lt]
  · exact (mark_bounds N L i.val i.isLt hL).1
  · exact (mark_bounds N L i.val i.isLt hL).2

theorem marker_low (N L : ℕ) [NeZero L] (hL : 16*width N+20<L) (i : Fin N)
    (hi : i.val < N/2) : 2*(marker N L i).val<L := by
  have H := marker_val N L hL i
  have hb := parabola_bound N i.val i.isLt
  have hL' : 16*(width N:ℤ)+20<(L:ℤ) := by exact_mod_cast hL
  rw [markerInt,markFlag,if_pos hi,mul_zero,add_zero] at H
  exact_mod_cast (show 2*((marker N L i).val:ℤ)<L by omega)

theorem marker_high (N L : ℕ) [NeZero L] (hL : 16*width N+20<L) (i : Fin N)
    (hi : N/2 ≤ i.val) : L≤2*(marker N L i).val := by
  have H := marker_val N L hL i
  have hb := parabola_bound N i.val i.isLt
  have hL' : 16*(width N:ℤ)+20<(L:ℤ) := by exact_mod_cast hL
  rw [markerInt,markFlag,if_neg (Nat.not_lt.mpr hi),mul_one] at H
  exact_mod_cast (show (L:ℤ)≤2*((marker N L i).val:ℤ) by omega)

/-- All nonzero ordered differences of the marker set are distinct. -/
theorem marker_sidon (N L : ℕ) [NeZero L] (hL : 16*width N+20<L)
    (i j k l : Fin N) (hij : i≠j)
    (he : marker N L i-marker N L j=marker N L k-marker N L l) :
    i=k ∧ j=l := by
  have ha := mark_bounds N L i.val i.isLt hL
  have hb := mark_bounds N L j.val j.isLt hL
  have hc := mark_bounds N L k.val k.isLt hL
  have hd := mark_bounds N L l.val l.isLt hL
  have Ha := parabola_bound N i.val i.isLt
  have Hb := parabola_bound N j.val j.isLt
  have Hc := parabola_bound N k.val k.isLt
  have Hd := parabola_bound N l.val l.isLt
  have hL' : 16*(width N:ℤ)+20<(L:ℤ) := by exact_mod_cast hL
  have hpos : 0<(L:ℤ) := by exact_mod_cast (NeZero.pos L)
  have hflag1 := flag_bounds N i.val
  have hflag2 := flag_bounds N j.val
  have hflag3 := flag_bounds N k.val
  have hflag4 := flag_bounds N l.val
  unfold marker at he
  rw [← Int.cast_sub,← Int.cast_sub,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd] at he
  obtain ⟨q,hq⟩ := he
  have hqB : -1≤q ∧ q≤1 := by
    constructor
    · by_contra! H
      have hh := mul_le_mul_of_nonneg_left (show q≤ -2 by omega) hpos.le
      rw [← hq] at hh
      omega
    · by_contra! H
      have hh := mul_le_mul_of_nonneg_left (show 2≤q by omega) hpos.le
      rw [← hq] at hh
      omega
  let e := parabola N k.val-parabola N l.val-(parabola N i.val-parabola N j.val)
  let delta := markFlag N k.val-markFlag N l.val-(markFlag N i.val-markFlag N j.val)
  have heB : -(2*(width N:ℤ))<e ∧ e<2*(width N:ℤ) := by dsimp [e]; omega
  have hdB : -2≤delta ∧ delta≤2 := by dsimp [delta]; omega
  have hEq : e+(3*((L:ℤ)/4))*delta=(L:ℤ)*q := by
    dsimp [e,delta]
    unfold markerInt at hq
    linear_combination hq
  have hz : e=0 := separation _ _ _ _ _ _ hL' (by positivity)
    (by omega) hdB hqB heB hEq
  have hpar : parabola N i.val-parabola N j.val=parabola N k.val-parabola N l.val := by dsimp [e] at hz; omega
  obtain ⟨h1,h2⟩ := parabola_diff_unique N i.val j.val k.val l.val i.isLt j.isLt k.isLt l.isLt
    (fun h => hij (Fin.ext h)) hpar
  exact ⟨Fin.ext h1,Fin.ext h2⟩

theorem marker_injective (N L : ℕ) [NeZero L] (hL : 16*width N+20<L) :
    Function.Injective (marker N L) := by
  intro i j h
  by_contra hn
  have he : marker N L i-marker N L j=marker N L j-marker N L j := by rw [h]
  exact hn (marker_sidon N L hL i j j j hn he).1

/-- For a nonzero layer shift, the two members of any marker pair cannot
both shift back to another marker. -/
theorem marker_pair_hit (N L : ℕ) [NeZero L] (hL : 16*width N+20<L)
    (i j : Fin N) (hij : i≠j) (r : ZMod L) (hr : r≠0) :
    (¬ ∃ k,marker N L k=marker N L i-r) ∨ (¬∃ k,marker N L k=marker N L j-r) := by
  classical
  by_contra! h
  obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩ := h
  have he : marker N L i-marker N L j=marker N L k-marker N L l := by rw [hk,hl]; abel
  have hk' := (marker_sidon N L hL i j k l hij he).1
  rw [← hk'] at hk
  apply hr
  linear_combination hk

#print axioms marker_sidon
#print axioms marker_pair_hit
end UniversalFuglede
