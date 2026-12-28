module
public import Sharp.Lift28Size
public import Sharp.Lift28Witness
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Lift

open Landau.Velocity.Atom

open Landau.Velocity.Walk Landau.Sharp.Dual Landau.Sharp.Dual.Prompt
open Landau.Sharp.Dual.Prompt.Slide
variable {ξ : Curve 3} {k : Fin 3}

/-- The single extra statistic may be any continuous, integrable
function of the initial velocities. Its values are matched exactly,
simultaneously with the prescribed diffusivities. -/
theorem test (hv : MomentFlow ξ) (ht : 0 < t)
    (hm : MinDiffusion (ξ 0) (diffusivity (ξ 0) k))
    {g : Space 3 → ℝ} (hc : Continuous g) (hi : Integrable g (ξ 0))
    (h : ∀ (I : Type) (_ : Fintype I) (C : Cloud I 3), Fintype.card I ≤ 12 →
      Standard C.start → diffusivity C.start = diffusivity (ξ 0) →
      inside t (diffusivity C.start k) →
      (∫ v, g v ∂C.start) = (∫ v, g v ∂ξ 0) →
      deriv (Shift.cloudEnergy C k t) 1 ≤ threshold t (diffusivity C.start k)) :
    ScaledD ξ t ≤ 4 := by
  by_cases hs : inside t (diffusivity (ξ 0) k)
  · by_contra! hh
    obtain ⟨E,_,_,_⟩ := universal_realization Early.h3
    obtain ⟨I,hI,C,hcard,hn,hd,he,hbad⟩ := witness Early.h3 E hv ht hh hc hi
    have hs' : inside t (diffusivity C.start k) := by rw [hd];exact hs
    have hm' : MinDiffusion C.start (diffusivity C.start k) := by
      unfold MinDiffusion
      rw [hd]
      exact hm
    obtain ⟨hu,h₀⟩ := E.velocity_solution hn Early.h3
    exact hbad.not_ge (Slide.cloud hu h₀ ht hm' hs'
      (h I hI C (by simpa using hcard) hn hd hs' he))
  exact Prompt.frame hv hm ht (escape.mp hs)

theorem from_first (hv : MomentFlow ξ) (ht : 0 < t)
    (hm : MinDiffusion (ξ 0) (diffusivity (ξ 0) k))
    (hi : Integrable (fun v => Real.sqrt (r2 (Shift.off k v))) (ξ 0))
    (h : (∫ v, Real.sqrt (r2 (Shift.off k v)) ∂ξ 0) ≤
      Real.sqrt (Axial.timeX t)*threshold t (diffusivity (ξ 0) k)) : ScaledD ξ t ≤ 4 := by
  refine test hv ht hm ?cont hi ?claim
  case claim =>
    intro I _ C _ hn hd hs he
    apply first_cloud hn ht (small hs)
    rw [he,hd]
    exact h
  unfold Shift.off r2
  fun_prop

#print axioms test
#print axioms from_first

end Lift

end
end Landau.Sharp
