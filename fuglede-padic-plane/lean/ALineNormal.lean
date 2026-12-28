import AScaleNormal
open Set Topology Function
namespace AIndependent.Fug.Analysis
noncomputable section
variable (p:ℕ) [Fact p.Prime]
local notation "I" => ℤ_[p]
local notation "P" => ℚ_[p]
def lineDigits (m:ℕ) : (Fin 1→I) →+ ZMod (p^m) where
 toFun x:=(PadicInt.toZModPow m) (x 0)
 map_zero':=map_zero _
 map_add' _ _:=map_add _ _ _
theorem lineDigits_on (m:ℕ) : Surjective (lineDigits p m):=by
 intro t;obtain ⟨a,e⟩:=reduction_onto p m t;exact ⟨fun _=>a,e⟩
theorem lineDigits_open (m:ℕ) (S:Set (ZMod (p^m))) : IsOpen ((lineDigits p m) ⁻¹' S) :=
 allDigits_open p 1 m ((fun z:Fin 1→ZMod (p^m) => z 0) ⁻¹' S)
theorem line_normal (T:Set (Fin 1→P)) (K:IsCompact T) (O:IsOpen T) (NE:T.Nonempty) :
 ∃ c:P,c≠0 ∧ ∃ n:ℕ,∀ m≥n,∃ A:Finset (ZMod (p^m)),A.Nonempty ∧
 T=scalarEmbed p 1 c '' ((lineDigits p m) ⁻¹' (↑A:Set _)) := by
 classical
 obtain ⟨c,nz,n,hn⟩:=compact_open_normal p 1 T K O
 refine ⟨c,nz,n,fun m hm=>?_⟩
 obtain ⟨A,ea⟩:=hn m hm
 let ev: (Fin 1→ZMod (p^m)) → ZMod (p^m) := fun a=>a 0
 let B:=A.image ev
 have E: ((allDigits p 1 m) ⁻¹' (↑A:Set _)) = ((lineDigits p m) ⁻¹' (↑B:Set _)) := by
   ext x;constructor
   · intro hx;exact Finset.mem_image.mpr ⟨_,hx,rfl⟩
   · intro hx;obtain ⟨y,hy,eq⟩:=Finset.mem_image.mp hx
     have ey:y=allDigits p 1 m x:=funext fun i=>by have e:i=0:=Subsingleton.elim _ _;subst i;exact eq
     change allDigits p 1 m x∈A; rwa [←ey]
 have et : T=scalarEmbed p 1 c '' ((lineDigits p m) ⁻¹' (↑B:Set _)) := ea.trans (congrArg _ E)
 obtain ⟨x,hx⟩:=NE;rw [et] at hx;obtain ⟨y,hy,_⟩:=hx
 exact ⟨B,⟨_,hy⟩,et⟩
theorem vector_normal (d:ℕ) (T:Set (Fin d→P)) (K:IsCompact T) (O:IsOpen T) (NE:T.Nonempty) :
 ∃ c:P,c≠0 ∧ ∃ n:ℕ,∀ m≥n,∃ A:Finset (Fin d→ZMod (p^m)),A.Nonempty ∧
 T=scalarEmbed p d c '' ((allDigits p d m) ⁻¹' (↑A:Set _)) := by
 obtain ⟨c,nz,n,hn⟩:=compact_open_normal p d T K O
 refine ⟨c,nz,n,fun m hm=>?_⟩
 obtain ⟨A,ea⟩:=hn m hm
 obtain ⟨x,hx⟩:=NE;rw [ea] at hx;obtain ⟨y,hy,_⟩:=hx
 exact ⟨A,⟨_,hy⟩,ea⟩
#print axioms line_normal
#print axioms vector_normal
end
end AIndependent.Fug.Analysis
