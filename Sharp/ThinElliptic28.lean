module
public import Sharp.ThinAway28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Thin

open Landau.Dynamics Landau.Velocity.Atom


open Landau.Paper.TwoBeamAudit Landau.Velocity.Radial

theorem lower_sup (hd : 2 ≤ d) (ht : 0 < t) (hb : b ≤ 1) :
    ENNReal.ofReal (d / (Real.exp (2*t)-1)) ≤ supD d b t := by
  apply le_of_tendsto (ENNReal.tendsto_ofReal (limitD_top d ht))
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with η he
  have h : Fraction η := ⟨he.1,he.2⟩
  apply le_of_tendsto (ENNReal.tendsto_ofReal (h.production_limit hd ht.le))
  filter_upwards [Ioo_mem_nhdsGT h.pos] with ε hε
  rw [Radial.profile,ENNReal.ofReal_toReal (((h.blend hε).regular hd).finite t ht.le)]
  exact smooth_isotropic hd ht hb ((h.blend hε).datum hd)
    (((h.blend hε).isotropicPath hd).iso 0 le_rfl)

theorem lower_restricted (hd : 2 ≤ d) (ht : 0 < t) (hb : b ≤ 1) :
    (d:ℝ) ≤ restricted d b t := by
  have hl := ENNReal.toReal_mono (sup_finite hd ht b) (lower_sup hd ht hb)
  have hp := Peak.exp_pos ht
  rw [ENNReal.toReal_ofReal (by positivity),div_le_iff₀ hp,mul_comm] at hl
  exact hl

theorem upper_restricted (hd : 2 ≤ d) (ht : 0 < t) (hb : 16*t ≤ b) :
    restricted d b t ≤ (d:ℝ)+32*(t/b) := by
  have hp := Peak.exp_pos ht
  have h₁ : 16 ≤ b/t := (le_div_iff₀ ht).mpr hb
  have h : ENNReal.ofReal (Real.exp (2*t)-1) * supD d b t ≤
      ENNReal.ofReal ((d:ℝ)+32*(t/b)) := by
    rw [supD,ENNReal.mul_iSup]
    refine iSup_le fun f => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hf => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun ha => ?_
    have hA : Away (densityMeasure (f 0)) (b/t*t) := by rw [div_mul_cancel₀ _ ht.ne']; exact ha
    have hout := original_outer hd ht h₁ hf hA
    rw [show 32/(b/t) = 32*(t/b) by rw [div_eq_mul_inv 32,inv_div] ] at hout
    exact hout
  rw [← ENNReal.ofReal_toReal (sup_finite hd ht b),← ENNReal.ofReal_mul hp.le] at h
  have hpos : 0 < b := lt_of_lt_of_le (by positivity) hb
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-- The lower diffusivity threshold may go to zero, as long as it is
asymptotically larger than t. The supremum is over the original smooth
solutions and the initial data may depend on time. -/
theorem elliptic_limit (hd : 2 ≤ d) {η : ℝ → ℝ}
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), η t ≤ 1)
    (hη : Tendsto (fun t => η t / t) (𝓝[>] (0:ℝ)) atTop) :
    Tendsto (fun t => restricted d (η t) t) (𝓝[>] (0:ℝ)) (𝓝 (d:ℝ)) := by
  have hu := (hη.inv_tendsto_atTop.const_mul 32).const_add (d:ℝ)
  simp only [mul_zero,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,he] with t ht hh using lower_restricted hd ht hh
  filter_upwards [self_mem_nhdsWithin,hη.eventually (eventually_ge_atTop 16)] with t ht hk
  change restricted d (η t) t ≤ (d:ℝ)+32*(η t/t)⁻¹
  rw [inv_div]
  exact upper_restricted hd ht ((le_div_iff₀ (show 0 < t from ht)).mp hk)

#print axioms lower_restricted
#print axioms upper_restricted
#print axioms elliptic_limit

end Thin

end
end Landau.Sharp
