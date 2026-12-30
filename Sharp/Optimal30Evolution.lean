module
public import Sharp.Optimal30Input
public import Sharp.Optimal30Exact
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
variable {g : V d → ℝ} {u : ℝ → V d → ℝ}

/-- Production on the flow from the initial density alone. -/
def evolution (hd : 2 ≤ d) (g : V d → ℝ) (hg : Data g) (s : ℝ) : ℝ≥0∞ :=
  Paper.production ((hg.realize hd).choose s)

theorem evolution_eq (hd : 2 ≤ d) (hg : Data g) (h : Paper.Solution f g)
    (ht : 0 ≤ t) : evolution hd g hg t = Paper.production (f t) := by
  obtain ⟨_,hf,hu⟩ := (hg.realize hd).choose_spec
  unfold evolution
  rw [Paper.production_eq (hf.1.slices t ht),Paper.production_eq (h.slices t ht)]
  exact closedD_congr (hu f h t ht)

/-- In particular the subtraction in the closed production has lost
no information. This identity is also valid for infinite Fisher energy. -/
theorem no_truncation (hd : 2 ≤ d) (hg : Data g) (h : Paper.Solution f g)
    (ht : 0 ≤ t) :
    Paper.fisher (f t) = evolution hd g hg t + (d:ℝ≥0∞) := by
  have hu : (∫ x, f t x) = 1 :=
    ((Article.weak_iff.mpr h).mass_at hd ht).trans hg.2.2.1
  rw [evolution_eq hd hg h ht,Paper.energy_split hd (h.slices _ ht),
    hu,one_pow,mul_one,ENNReal.ofReal_natCast]

theorem data_atTime (hd : 2 ≤ d) (ht : 0 ≤ t) :
    (⨆ (ρ : V d → ℝ) (hρ : Data ρ), evolution hd ρ hρ t) = atTime d t := by
  apply le_antisymm
  · refine iSup_le fun ρ => iSup_le fun hρ => ?_
    exact le_iSup_of_le (hρ.realize hd).choose
      (le_iSup_of_le (hρ.realize hd).choose_spec.2.1 le_rfl)
  refine iSup_le fun u => iSup_le fun hu => ?_
  have hρ : Data (u 0) := hu.2
  rw [← evolution_eq hd hρ hu.1 ht]
  exact le_iSup_of_le (u 0) (le_iSup_of_le hρ le_rfl)

/-- The inner supremum ranges over initial densities only. -/
theorem data_supremum (hd : 2 ≤ d) :
    (⨆ (s : ℝ) (_ : 0 < s), ENNReal.ofReal (Real.exp (2*s)-1) *
      (⨆ (ρ : V d → ℝ) (hρ : Data ρ), evolution hd ρ hρ s)) =
      (d:ℝ≥0∞)+1 := by
  rw [← exact_value hd]
  unfold allTimes
  exact iSup_congr fun s => iSup_congr fun hs => congrArg _ (data_atTime hd hs.le)

#print axioms evolution_eq
#print axioms no_truncation
#print axioms data_atTime
#print axioms data_supremum

end Optimal
end
end Landau.Sharp
