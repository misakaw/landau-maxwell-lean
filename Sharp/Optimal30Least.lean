module
public import Sharp.SharpStatement28
public import Sharp.Target
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Optimal
variable {d : ℕ}

open Landau.Velocity.Walk Landau.Dynamics Landau.Paper Landau.Paper.TwoBeamAudit
variable {ν : Curve d} {t C : ℝ} {f : ℝ → V d → ℝ}

/-- Any strictly smaller constant is violated by an admissible smooth
datum at every sufficiently small positive time. The datum may depend
on time. -/
theorem witness (hd : 2 ≤ d) (hC : C < (d:ℝ)+1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ f : ℝ → V d → ℝ, testData f ∧
      C < (Real.exp (2*t)-1)*(Paper.production (f t)).toReal := by
  have h := smooth_near_sharp hd (sub_pos.mpr hC)
  rw [sub_sub_cancel] at h
  exact h

/-- A real bound on an arbitrarily short open interval already forces
the optimal lower bound. -/
theorem necessary (hd : 2 ≤ d) {T : ℝ} (hT : 0 < T)
    (h : ∀ f : ℝ → V d → ℝ, testData f → ∀ t ∈ Ioo 0 T,
      (Real.exp (2*t)-1)*(Paper.production (f t)).toReal ≤ C) : (d:ℝ)+1 ≤ C := by
  by_contra! hC
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 T :=
    Ioo_mem_nhdsGT hT
  obtain ⟨t,ht,f,hf,hw⟩ := (hs.and (witness hd hC)).exists
  exact (not_lt_of_ge (h f hf t ht)) hw

theorem real_bound (h : Cap d) (hf : testData f) (ht : 0 < t) :
    (Real.exp (2*t)-1)*(Paper.production (f t)).toReal ≤ (d:ℝ)+1 := by
  have hp : 0 ≤ Real.exp (2*t)-1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have hh := ENNReal.toReal_mono (by finiteness) (h f hf t ht)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp,
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_natCast,ENNReal.toReal_one] at hh
  exact hh

#print axioms witness
#print axioms necessary
#print axioms real_bound

end Optimal
end
end Landau.Sharp
