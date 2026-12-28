module
public import Sharp.Half28Response
public import Sharp.Lift28Frame
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Half

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {β : ℝ}

open Lift Landau.Sharp.Dual Landau.Sharp.Dual.Prompt
open Landau.Sharp.Dual.Prompt.Slide
variable {ξ : Curve 3} {k : Fin 3}

theorem from_first (hv : MomentFlow ξ) (ht : 0 < t)
    (hm : MinDiffusion (ξ 0) (diffusivity (ξ 0) k))
    (hi : Integrable (fun v => Real.sqrt (r2 (Shift.off k v))) (ξ 0))
    (h : (∫ v, Real.sqrt (r2 (Shift.off k v)) ∂ξ 0) ≤
      2*Real.sqrt (Axial.timeX t)*threshold t (diffusivity (ξ 0) k)) : ScaledD ξ t ≤ 4 := by
  refine Lift.test hv ht hm ?cont hi ?claim
  case claim =>
    intro I _ C _ hn hd hs he
    apply Half.first_cloud hn ht (small hs)
    rw [he,hd]
    exact h
  unfold Shift.off r2
  fun_prop

/-- In a principal frame a universal first-moment criterion holds at
all positive times. -/
theorem frame (hv : MomentFlow ξ)
    (hm : MinDiffusion (ξ 0) (diffusivity (ξ 0) k))
    (h : Real.sqrt 3*first (ξ 0) (e k) ≤ 4*diffusivity (ξ 0) k)
    (ht : 0 < t) : ScaledD ξ t ≤ 4 := by
  have hi := integrable_distance (hv.normal 0 le_rfl).normalized (e k)
  unfold Lift.first at h
  rw [funext (distance_axis k)] at hi
  simp only [distance_axis] at h
  apply from_first hv ht hm hi
  have hb := first_budget (b := (∫ v, Real.sqrt (r2 (Shift.off k v)) ∂ξ 0)/2)
    ht hm.1 (by linarith only [h])
  linarith only [hb]

/-- Any normalized weak solution exceeding 4 must have substantial
mean transverse radius on a principal axis. The estimate uses the
original data and involves no bound on their support. -/
theorem necessary (hv : Weak ξ) (hn : Normalized (ξ 0)) (ht : 0 < t)
    (hh : 4 < ScaledD ξ t) :
    ∃ w : Space 3, r2 w = 1 ∧
      let δ := Thin.transverse (ξ 0) w / 2
      inside t δ ∧ 2*Real.sqrt (Axial.timeX t)*threshold t δ < first (ξ 0) w ∧
        4*δ < Real.sqrt 3*first (ξ 0) w := by
  obtain ⟨γ,k,w,hγ,hk,hw,hδ,hf,he⟩ := axes_with_first hv hn
  rw [Early.q3] at hδ
  rw [← he t ht] at hh
  have hs : inside t (diffusivity (γ 0) k) := by
    by_contra ha
    exact hh.not_ge (Prompt.frame hγ hk ht (escape.mp ha))
  refine ⟨w,hw,?_⟩
  dsimp only
  rw [hδ,hf,show ∀ z : ℝ, 2*z/2 = z by intro z;ring]
  refine ⟨hs,?_,lt_of_not_ge fun h => hh.not_ge (Half.frame hγ hk h ht)⟩
  have hi := integrable_distance (hγ.normal 0 le_rfl).normalized (e k)
  unfold Lift.first
  rw [funext (distance_axis k)] at hi
  simp only [distance_axis]
  exact lt_of_not_ge fun h => hh.not_ge (Half.from_first hγ ht hk hi h)

/-- An additional exclusion at any fixed time, in unrotated coordinates. -/
theorem weak (hv : Weak ξ) (hn : Normalized (ξ 0)) (ht : 0 < t)
    (h : ∀ w : Space 3, r2 w = 1 → inside t (Thin.transverse (ξ 0) w / 2) →
      first (ξ 0) w ≤ 2*Real.sqrt (Axial.timeX t)*threshold t (Thin.transverse (ξ 0) w / 2)) :
    ScaledD ξ t ≤ 4 := by
  by_contra! hb
  obtain ⟨w,hw,hs,hg,_⟩ := necessary hv hn ht hb
  exact hg.not_ge (h w hw hs)

#print axioms frame
#print axioms necessary
#print axioms weak

end Half

end
end Landau.Sharp
