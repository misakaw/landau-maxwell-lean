module
public import Sharp.LogSupport29Axis
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LogSupport
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
variable {k i : Fin d} {n m : ℕ} {c t : ℝ} {x : Space d}
    {μ ν : Measure (Space d)} {f g p u : Space d → ℝ} {F : ℝ → Space d → ℝ}
open Landau.Velocity.LocalLimit
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → Space d}
    {a b W Z : Ω → ℝ} {U : Space d → Space d} {A K : ℝ}

variable (h : Axis μ ν k A K U f p)
include h

theorem Axis.paired [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {ρ : Measure (Space d)} (hx : MeasurePreserving X P μ) (hz : MemLp Z 2 P)
    (hg : Source ρ g) (hy : MeasurePreserving Y P ρ)
    (he : ∀ᵐ w ∂P, Y w = X w+(A*(t*Z w)) • e k) :
    Moving.H μ+t*(∫ w, Z w*p (U (X w)) ∂P)-t^2*K*(∫ w, Z w^2 ∂P) ≤ Moving.H ρ := by
  have hp : Integrable (fun w => Z w*p (U (X w))) P :=
    hz.integrable_mul (h.mem.comp_measurePreserving (h.image.comp hx))
  have hq : Integrable (fun w => Z w^2) P := hz.integrable_sq
  let W := fun w => t*(Z w*p (U (X w)))-t^2*K*Z w^2
  have hw : Integrable W P := (hp.const_mul t).sub (hq.const_mul (t^2*K))
  have ha : ∀ᵐ w ∂P, Real.log (f (X w))+W w ≤ Real.log (f (Y w)) := by
    filter_upwards [he] with w h₀
    rw [h₀]
    unfold W
    linarith only [h.lower (X w) (t*Z w)]
  have hh := compare h.source hg hx hy hw ha
  unfold W at hh
  rw [integral_sub (hp.const_mul t) (hq.const_mul (t^2*K)),
    integral_const_mul,integral_const_mul] at hh
  linarith only [hh]

theorem Axis.sign [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hx : MeasurePreserving X P μ) (hz : MemLp Z 2 P)
    (hs : ∀ t : ℝ, 0 < t → ∃ (ρ : Measure (Space d)) (g : Space d → ℝ) (Y : Ω → Space d),
      Source ρ g ∧ MeasurePreserving Y P ρ ∧
      (∀ᵐ w ∂P, Y w = X w+(A*(t*Z w)) • e k) ∧ Moving.H ρ ≤ Moving.H μ) :
    (∫ w, Z w*p (U (X w)) ∂P) ≤ 0 := by
  let C := K*(∫ w, Z w^2 ∂P)
  have ht : Tendsto (fun t : ℝ => t*C) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul] using hi.mul_const C
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨ρ,g,Y,hg,hy,he,hh⟩ := hs t ht
  apply le_of_mul_le_mul_left _ (show 0 < t from ht)
  unfold C
  linarith only [h.paired hx hz hg hy he,hh]

#print axioms Axis.paired
#print axioms Axis.sign

end LogSupport
end
end Landau.Sharp
