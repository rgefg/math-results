import BBKernel
import BASplit
noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace
namespace BU.AuxP

theorem covary_bound {n : ℕ} [IsProbabilityMeasure (ga n)] (h : Law n) {f : E n → E n}
    (hf : LipschitzWith 1 f) (he : ∀ x, f (-x) = f x) (_hm : (∫ x, f x ∂ga n) = 0) :
    (∑ i, ∑ j, cc i * cc j * covary f (xx i * xx j + yy i * yy j)) ≤
      0.14807 * pair (ga n) f f :=
  kernel_estimate h (fun {_} hf {_} hd hd' s hs => split_cov h hf hd hd' s hs) hf he

#print axioms covary_bound
end BU.AuxP
