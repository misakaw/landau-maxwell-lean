module
public import Sharp.SplitHeat29TangentStability
public import Sharp.Planar28Exact
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Tangent
open Turn Two Landau.Velocity.Walk BeamModel
variable {i j k : Fin d} {T δ : ℝ} {G : Profile} {p : Space d}

open Landau.Paper Landau.Paper.TwoBeamAudit

/-- The exact physical supremum with the sole time restriction 0 < t ≤ a. -/
def shortSup (d : ℕ) (a : ℝ) :=
  ⨆ t ∈ Ioc 0 a, ENNReal.ofReal (Real.exp (2*t)-1)*atTime d t

theorem slice (hd : 2 ≤ d) (ht : 0 < t) :
    ENNReal.ofReal (Real.exp (2*t)-1)*atTime d t =
      ENNReal.ofReal (scaledSupremum d t) := by
  rw [same_production hd ht,scaledSupremum,ENNReal.ofReal_mul
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))),
    ENNReal.ofReal_toReal (fixed_time_bounds (static_estimate hd) hd ht).1]

theorem exact_of_bound (hd : 2 ≤ d) (ha : 0 < a)
    (h : ∀ t ∈ Ioc 0 a, scaledSupremum d t ≤ (d:ℝ)+1) :
    shortSup d a = (d:ℝ≥0∞)+1 := by
  apply le_antisymm
  · refine iSup_le fun t => iSup_le fun ht => ?_
    rw [slice hd ht.1]
    have he := ENNReal.ofReal_le_ofReal (h t ht)
    rw [ENNReal.ofReal_add (by positivity) zero_le_one,ENNReal.ofReal_natCast,
      ENNReal.ofReal_one] at he
    exact he
  apply le_of_tendsto (physical_short_time hd)
  filter_upwards [Ioc_mem_nhdsGT ha] with t ht
  exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)

theorem initial_of_bound (hd : 2 ≤ d)
    (hh : ∀ᶠ t in 𝓝[>] (0:ℝ), scaledSupremum d t ≤ (d:ℝ)+1) :
    ∃ a > (0:ℝ), ∀ b ∈ Ioc 0 a, shortSup d b = (d:ℝ≥0∞)+1 := by
  obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hh
  refine ⟨a,ha,?_⟩
  intro b hb
  exact exact_of_bound hd hb.1 (fun _ ht => h ⟨ht.1,ht.2.trans hb.2⟩)

#print axioms exact_of_bound
#print axioms initial_of_bound

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
