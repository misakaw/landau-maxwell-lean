module

public import Landau.TwoBeams
public import Landau.JQHLSharpness

@[expose] public section

/-! Passing from regularized measures to the supremum over smooth,
positive initial densities. All comparisons take place in ℝ≥0∞ until
finiteness has been established on the positive time axis. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

open Atom

def scaledSupremum (d : ℕ) (t : ℝ) : ℝ :=
  (Real.exp (2*t)-1) * (JQHL.supremum d t).toReal

structure SupremumBounds (d : ℕ) : Prop where
  finite : ∀ t, 0 < t → JQHL.supremum d t ≠ ⊤
  bounds : ∀ t, 0 < t → d ≤ scaledSupremum d t ∧ scaledSupremum d t ≤ 128*d
  short_time : (d:ℝ)+1 ≤ liminf (scaledSupremum d) (𝓝[>] (0:ℝ))

theorem standard_le_sup (h : MomentFlow ν) (hS : StaticEstimate d)
    (hm : ∀ n, SmoothDatum (fun t => mix (ν t) (regR n) (regS n))) (ht : 0 < t) :
    closedD (canonicalDensity (ν t)) ≤ JQHL.supremum d t := by
  rw [JQHL.supremum_eq d ht.le]
  obtain ⟨hf,he⟩ := h.canonical hS ht
  have hs : Standard (densityMeasure (canonicalDensity (ν t))) := he ▸ h.normal t ht.le
  apply le_of_tendsto (hf.closedD_limit hs h.dim)
  refine Eventually.of_forall fun n => ?_
  rw [regDensity,← he]
  exact (hm n).le_sup t

theorem fixed_time_bounds (hS : StaticEstimate d) (hd : 2 ≤ d) (ht : 0 < t) :
    JQHL.supremum d t ≠ ⊤ ∧ d ≤ scaledSupremum d t ∧ scaledSupremum d t ≤ 128*d := by
  have h₁ := supremum_lower hd ht
  have h₂ := supremum_upper_of_comparison (d := d)
    (fun _ h => (h.sharp_of_static hS).rational) ht
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₂
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith : 0 < 2*t))
  have hl := ENNReal.toReal_mono hf h₁
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top h₂
  rw [ENNReal.toReal_ofReal (by positivity)] at hl hu
  rw [scaledSupremum,JQHL.supremum_eq d ht.le,mul_comm]
  exact ⟨hf,(div_le_iff₀ hp).mp hl,(le_div_iff₀ hp).mp hu⟩

theorem beams_bound (hS : StaticEstimate d) (hd : 2 ≤ d) (i : Fin d)
    (h : MomentFlow ν) (hl : AtomicLimits ν (Beams.pair i))
    (hm : ∀ n, SmoothDatum (fun t => mix (ν t) (regR n) (regS n))) :
    SupremumBounds d := by
  have hu (t : ℝ) (ht : 0 < t) := fixed_time_bounds hS hd ht
  refine ⟨fun t ht => (hu t ht).1,fun t ht => (hu t ht).2,?_⟩
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[>] (0:ℝ)) (scaledSupremum d) :=
    ⟨128*d,show ∀ᶠ t in 𝓝[>] (0:ℝ), scaledSupremum d t ≤ 128*d from
      (eventually_mem_set.mpr self_mem_nhdsWithin).mono (fun t ht => (hu t ht).2.2)⟩
  have hh := hl.exponential
  rw [Beams.exceptional i hd] at hh
  rw [← hh.liminf_eq]
  refine liminf_le_liminf ?_ hh.isBoundedUnder_ge hb.isCoboundedUnder_ge
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith : 0 < 2*t))
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hu t ht').1
    (standard_le_sup h hS hm ht')) hp.le

end
end Landau.Velocity
