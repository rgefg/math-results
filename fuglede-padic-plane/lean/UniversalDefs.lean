import UniversalGraph
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card

open scoped BigOperators
namespace UniversalFuglede
variable (p : ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

abbrev V := ZMod (p^3)
abbrev H := U p × V p

def toV : U p →+* V p :=
  ZMod.castHom (show p^3 ∣ p^4 by use p; ring) _
def redV : V p →+* P p :=
  ZMod.castHom (show p ∣ p^3 by exact dvd_pow_self _ (by decide)) _
def toRV : V p →+* R p :=
  ZMod.castHom (show p^2 ∣ p^3 by use p; ring) _
def liftV (x : P p) : V p := x.val
def liftRV (x : R p) : V p := x.val
def liftRU (x : R p) : U p := x.val
def liftVU (x : V p) : U p := x.val

def beta : V p := (p:V p)^2-2*(p:V p)-1

def F1 (f : H p) : Prop := redV p f.2 ≠ 0 ∧ redU p f.1 + redV p f.2 ≠ 0
def Fv (f : H p) : Prop := f.1 = 0 ∧ f.2 ≠ 0
def F0 (f : H p) : Prop := redU p f.1 ≠ 0 ∧
  toRV p (f.2 + (p:V p)*toV p f.1) = 0 ∧ f.2+(p:V p)*toV p f.1 ≠ 0
def Fminus (f : H p) : Prop := redU p f.1 ≠ 0 ∧ f.2 = beta p * toV p f.1
def F2 (f : H p) : Prop := ∃ w : R p, red p w ≠ 0 ∧
  f.1 = (p:U p)^2 * liftRU p w ∧ f.2 = -(p:V p) * liftRV p w
def F3 (f : H p) : Prop := ∃ c : P p, ∃ w : R p, c ≠ 0 ∧ red p w ≠ c ∧
  f.1 = shiftU p c ∧ f.2 = (p:V p) * liftRV p w
def F (f : H p) : Prop := F1 p f ∨ Fv p f ∨ F0 p f ∨ Fminus p f ∨ F2 p f ∨ F3 p f

def Ydigits (i j : P p) : ℕ := j.val + p*(j-i).val
def si (i : P p) : ℕ := if i=0 then p else 1+2*p+(p-1-i.val)*p^2
def Xi (i : P p) : U p := if i=0 then -(p:U p)^2 else liftU p i + if i=1 then (p:U p)^3 else 0
def di (i : P p) : ℕ := if i=0 then 0 else 1
def basePoint (i j k : P p) : H p :=
  (Xi p i + (p:U p)*(si p i : U p)*(Ydigits p i j : U p)+(p:U p)^3*(di p i:U p)*liftU p k,
   (Ydigits p i j : V p)+(p:V p)^2*liftV p k)
noncomputable def base : Finset (H p) :=
  Finset.univ.image (fun x : P p × P p × P p => basePoint p x.1 x.2.1 x.2.2)

def phase (x f : H p) : U p :=
  x.1*f.1+(p:U p)*liftVU p x.2 * liftVU p f.2

noncomputable def countPhase (A : Finset (H p)) (f : H p) (t : U p) : ℕ :=
  (A.filter (fun x => phase p x f = t)).card

/-- Cyclotomic zero criterion: counts constant on fibers over ZMod(p³). -/
def CycloZero (A : Finset (H p)) (f : H p) : Prop :=
  ∀ t : U p, ∀ k : P p, countPhase p A f t = countPhase p A f (t + shiftU p k)

def HasDiffProperty (A : Finset (H p)) : Prop :=
  ∀ x∈A, ∀ y∈A, x≠y → ¬ F p (x-y)

/-- Actual unique finite translational tiling, using a product subtype. -/
def TilePair (A T : Finset (H p)) : Prop :=
  Function.Bijective (fun x : (↑A : Set (H p)) × (↑T : Set (H p)) => x.1.val+x.2.val)

end UniversalFuglede
