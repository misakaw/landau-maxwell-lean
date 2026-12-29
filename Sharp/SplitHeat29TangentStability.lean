module
public import Sharp.SplitHeat29TangentGap
public import Sharp.ThinSmooth28
public import Sharp.SharpStatement28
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

open Landau.Paper.TwoBeamAudit

variable [NeZero d]

theorem fixed_of_spin (hd : 3 ≤ d) (hu : Spin d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), scaledSupremum d t + t/4 ≤ (d:ℝ)+1 := by
  have hd' : 2 ≤ d := by omega
  obtain ⟨a,ha,hh⟩ := gap_of_spin hd hu
  filter_upwards [self_mem_nhdsWithin,hh] with t ht hg
  have ht' : 0 < t := ht
  rw [← le_sub_iff_add_le,fixed_bound_iff hd' ht']
  intro ξ hv hn
  obtain ⟨η,i,_,hm,hk,_,_,he⟩ := Thin.axes hd' hv hn
  have hz := div_nonneg hk.1 ht'.le
  rw [← he t ht',le_sub_iff_add_le]
  exact (le_add_of_nonneg_right (le_min ha.le (mul_nonneg (by norm_num) hz))).trans
    (hg η i hm hk)

/-- Both constants are uniform over the original class. A single line
depending only on the initial covariance suffices on the whole interval. -/
theorem stability_of_spin (hd : 3 ≤ d) (hu : Spin d) :
    ∃ a > (0:ℝ), ∃ ε > (0:ℝ), ∀ f : ℝ → Space d → ℝ, testData f →
      ∃ w : Space d, r2 w = 1 ∧ ∀ t ∈ Ioc 0 a,
        Thin.actual f t + t/4 +
          min ε (1/32*(Thin.transverse (densityMeasure (f 0)) w / order d / t)) ≤
            (d:ℝ)+1 := by
  have hd' : 2 ≤ d := by omega
  obtain ⟨ε,hε,hg⟩ := gap_of_spin hd hu
  obtain ⟨a,ha,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hg
  refine ⟨a,ha,ε,hε,?_⟩
  intro f hf
  obtain ⟨ξ,i,w,hv,hm,hw,he,hx⟩ := Thin.realize hd' hf
  refine ⟨w,hw,?_⟩
  intro t ht
  rw [he,mul_div_cancel_left₀ _ (order_pos hd').ne',← hx t ht.1]
  exact hh ht ξ i hv hm

#print axioms fixed_of_spin
#print axioms stability_of_spin

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
