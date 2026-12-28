import BProductL2
open Set MeasureTheory BReverse
open scoped InnerProductSpace
namespace AIndependent.Fug.Analysis
noncomputable section
variable {G H:Type} [MeasurableSpace G] [MeasurableSpace H] {μ:Measure G} {ν:Measure H} [SFinite μ] [SFinite ν]
theorem norm_tensor (f:Lp ℂ 2 μ) (g:Lp ℂ 2 ν) : ‖tensor f g‖=‖f‖*‖g‖ := by
 have h:=congrArg Complex.re (tensor_inner f f g g)
 simp only [inner_self_eq_norm_sq_to_K,← map_pow, ← Complex.ofReal_mul,Complex.ofReal_re] at h
 change Complex.re (↑(‖tensor f g‖^2:ℝ):ℂ)=Complex.re ((↑(‖f‖^2:ℝ):ℂ)*(↑(‖g‖^2:ℝ):ℂ)) at h
 rw [←Complex.ofReal_mul] at h; simp only [Complex.ofReal_re] at h
 have A := norm_nonneg (tensor f g);have B:=mul_nonneg (norm_nonneg f) (norm_nonneg g)
 nlinarith [sq_nonneg (‖tensor f g‖-‖f‖*‖g‖),sq_nonneg (‖tensor f g‖+‖f‖*‖g‖)]
def tensorLeft (g:Lp ℂ 2 ν) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (μ.prod ν) := by
 let L:Lp ℂ 2 μ→ₗ[ℂ]Lp ℂ 2 (μ.prod ν) := {
   toFun:=fun f=>tensor f g
   map_add':= fun f f'=>by
     apply Lp.ext
     have h:= (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=ν)).ae (Lp.coeFn_add f f')
     filter_upwards [tensor_eq (f+f') g,tensor_eq f g,tensor_eq f' g,h,Lp.coeFn_add (tensor f g) (tensor f' g)] with z hz h1 h2 add es
     change (tensor f g + tensor f' g) z = (tensor f g) z + (tensor f' g) z at es
     change ((f+f') z.1)=f z.1+f' z.1 at add;rw [hz,es,h1,h2,add,add_mul]
   map_smul':= fun a f=>by
     apply Lp.ext
     have h:= (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=ν)).ae (Lp.coeFn_smul a f)
     filter_upwards [tensor_eq (a • f) g,tensor_eq f g,h,Lp.coeFn_smul a (tensor f g)] with z hz h1 sm es
     change (a • f) z.1 = a * f z.1 at sm
     change (a • (tensor f g)) z=a*(tensor f g) z at es
     change tensor (a • f) g z = (a • tensor f g) z
     rw [hz,es,h1,sm,mul_assoc] }
 exact L.mkContinuous ‖g‖ (fun f=>by change ‖tensor f g‖≤_;rw [norm_tensor,mul_comm])
def tensorRight (f:Lp ℂ 2 μ) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 (μ.prod ν) := by
 let L:Lp ℂ 2 ν→ₗ[ℂ]Lp ℂ 2 (μ.prod ν) := {
   toFun:=fun g=>tensor f g
   map_add':= fun g g'=>by
     apply Lp.ext
     have h:= (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ν)).ae (Lp.coeFn_add g g')
     filter_upwards [tensor_eq f (g+g'),tensor_eq f g,tensor_eq f g',h,Lp.coeFn_add (tensor f g) (tensor f g')] with z hz h1 h2 add es
     change (tensor f g + tensor f g') z = (tensor f g) z + (tensor f g') z at es
     change ((g+g') z.2)=g z.2+g' z.2 at add;rw [hz,es,h1,h2,add,mul_add]
   map_smul':= fun a g=>by
     apply Lp.ext
     have h:= (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ν)).ae (Lp.coeFn_smul a g)
     filter_upwards [tensor_eq f (a • g),tensor_eq f g,h,Lp.coeFn_smul a (tensor f g)] with z hz h1 sm es
     change (a • g) z.2 = a * g z.2 at sm
     change (a • (tensor f g)) z=a*(tensor f g) z at es
     change tensor f (a • g) z = (a • tensor f g) z
     rw [hz,es,h1,sm];ring }
 exact L.mkContinuous ‖f‖ (fun g=>by change ‖tensor f g‖≤_;rw [norm_tensor])
#print axioms tensorLeft
#print axioms tensorRight
end
end AIndependent.Fug.Analysis
