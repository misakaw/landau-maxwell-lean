module
public import Sharp.WorkVelocity28
public import Sharp.WorkIncrement28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Work

variable {M : ℝ → Fin d → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

variable {R : Curve d} {β : ℝ → ℝ} {Y Z V : Ω → Space d} {W : ℝ → Ω → Space d}


variable [IsProbabilityMeasure P]

/-- A physical Gaussian-smoothed curve need only have an L² tangent of
its laws. Its entropy is differentiable at the chosen time, and the
derivative pairs that velocity with the score of the *observed* law. -/
theorem Heat.derivative (h : Heat M R ν β) (ht : 0 < t)
    (hm : LawTangent P ν t Y V) :
    HasDerivAt (entropyAt ν) (workPair P (field R β t) Y V) t := by
  obtain ⟨hy,hV,W,hz,herr⟩ := hm
  have hv := h.velocity ht hy hV hz herr
  have h0 : Tendsto (fun r : ℝ => r) (𝓝[≠] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let L := fun r => workPair P (field R β t) Y (W r) - r*speedSq P (W r)/(2*β t)
  let U := fun r => workPair P (field R β (t+r)) (travel Y (W r) r) (W r) +
    r*speedSq P (W r)/(2*β (t+r))
  let c := workPair P (field R β t) Y V
  have hl : Tendsto L (𝓝[≠] (0:ℝ)) (𝓝 c) := by
    simpa only [zero_mul,zero_div,sub_zero] using
      (h.fixed_limit ht hy hv).sub ((h0.mul hv.total).div_const (2*β t))
  have hu : Tendsto U (𝓝[≠] (0:ℝ)) (𝓝 c) := by
    have hb := ((h.cont.tendsto t).comp (shift_limit t)).const_mul 2
    have he := (h0.mul hv.total).div hb (mul_pos (by norm_num) (h.pos _ ht)).ne'
    simpa only [zero_mul,zero_div,add_zero,Pi.div_apply,Function.comp_apply] using
      (h.work_limit ht hy hz hv).add he
  have hs : ∀ᶠ r in 𝓝[≠] (0:ℝ), min (L r) (U r) ≤ r⁻¹ • (entropyAt ν (t+r) - entropyAt ν t) ∧
      r⁻¹ • (entropyAt ν (t+r) - entropyAt ν t) ≤ max (L r) (U r) := by
    filter_upwards [hz,clock_event ht zero_lt_one] with r hr he
    have hh := h.increment ht he.2.1 hy hr
    exact signed_bracket he.1 hh.1 hh.2
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [min_self] using hl.min hu)
    (by simpa only [max_self] using hl.max hu)
    (hs.mono fun _ hr => hr.1) (hs.mono fun _ hr => hr.2)

#print axioms Heat.derivative

end Work

end
end Landau.Sharp
