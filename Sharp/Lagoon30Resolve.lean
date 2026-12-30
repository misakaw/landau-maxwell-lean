module
public import Sharp.Lagoon30Four
public import Sharp.Facet29Nominal
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Lagoon
variable {d : ℕ}

variable {j t : ℝ} {E F : ℝ → ℝ}

open Facet (Bounds pZ pZd pC pCd)
variable {Z C : ℝ → ℝ}

theorem normalize (h : System j E F) (hj : j ∈ Icc (0:ℝ) (1/3))
    (ht : t ∈ Ioc (0:ℝ) (103/1000))
    (hz : DifferentiableAt ℝ Z t) (hc : DifferentiableAt ℝ C t)
    (he : ∀ s, 0 < s → E s = s*(Z s-pZ j s))
    (hf : ∀ s, 0 < s → F s = s^2*(C s-pC j s)) :
    Bounds j t (Z t) (deriv Z t) (C t) (deriv C t) := by
  have hs := hasDerivAt_id' t
  have h1 : HasDerivAt (pZ j) (pZd j t) t := by
    convert (((hs.const_mul j).div_const 2).const_sub 1).sub
      (((hs.pow 2).const_mul (j*(1-2*j))).div_const 6) using 1
    · rfl
    norm_num [pZd]
    ring
  have h2 : HasDerivAt (pC j) (pCd j t) t := by
    convert (((hs.const_mul (5*j)).div_const 3).const_sub 1).add
      (((hs.pow 2).const_mul ((9*j-2)*j)).div_const 4) using 1
    · rfl
    norm_num [pCd]
    ring
  have h₁ : HasDerivAt E
      ((Z t-pZ j t)+t*(deriv Z t-pZd j t)) t := by
    have hg := hs.mul (hz.hasDerivAt.sub h1)
    rw [one_mul] at hg
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with s h'
    exact he s h'
  have h₂ : HasDerivAt F
      (2*t*(C t-pC j t)+t^2*(deriv C t-pCd j t)) t := by
    have hg := (hs.pow 2).mul (hc.hasDerivAt.sub h2)
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at hg
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with s h'
    exact hf s h'
  obtain ⟨ha,hb,hu,hv⟩ := h.errors hj ht (he t ht.1) (hf t ht.1) h₁.deriv h₂.deriv
  exact ⟨ha,hb,hu,hv⟩

#print axioms normalize

end Lagoon
end
end Landau.Sharp
