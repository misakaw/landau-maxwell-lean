module
public import Sharp.WorkComparison28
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

theorem Heat.increment (h : Heat M R ν β) (ht : 0 < t) (hr : 0 < t+r)
    (hy : MeasurePreserving Y P (ν t))
    (hz : MeasurePreserving (travel Y V r) P (ν (t+r))) :
    r*(workPair P (field R β t) Y V - r*speedSq P V/(2*β t)) ≤
        entropyAt ν (t+r) - entropyAt ν t ∧
      entropyAt ν (t+r) - entropyAt ν t ≤
        r*(workPair P (field R β (t+r)) (travel Y V r) V + r*speedSq P V/(2*β (t+r))) := by
  have he (x y : ℝ) : x * (r*y) = r * (x*y) := by ring
  constructor
  · have hu := h.compare ht hr hy hz
    have hsub (z : Ω) (i : Fin d) : travel Y V r z i - Y z i = r * V z i := by simp [travel]
    simp only [hsub,mul_pow,he (D _ _ _),integral_const_mul,← Finset.mul_sum] at hu
    have hh := neg_le_neg hu
    rw [neg_sub,neg_sub] at hh
    refine le_trans (le_of_eq ?_) hh
    unfold speedSq workPair
    ring
  · have hu := h.compare hr ht hz hy
    have hsub (z : Ω) (i : Fin d) : Y z i - travel Y V r z i = -(r * V z i) := by simp [travel]
    simp only [hsub,neg_sq,mul_neg,integral_neg,Finset.sum_neg_distrib,
      mul_pow,he (D _ _ _),integral_const_mul,← Finset.mul_sum] at hu
    exact hu.trans_eq (by unfold speedSq workPair; ring)

theorem signed_bracket {v L U : ℝ} (hr : r ≠ 0) (hl : r*L ≤ v) (hu : v ≤ r*U) :
    min L U ≤ r⁻¹ • v ∧ r⁻¹ • v ≤ max L U := by
  rw [smul_eq_mul,mul_comm,← div_eq_mul_inv]
  rcases lt_or_gt_of_ne hr with h|h
  · exact ⟨(min_le_right _ _).trans ((le_div_iff_of_neg h).mpr (by rwa [mul_comm])),
      ((div_le_iff_of_neg h).mpr (by rwa [mul_comm])).trans (le_max_left _ _)⟩
  · exact ⟨(min_le_left _ _).trans ((le_div_iff₀ h).mpr (by rwa [mul_comm])),
      ((div_le_iff₀ h).mpr (by rwa [mul_comm])).trans (le_max_right _ _)⟩

#print axioms Heat.increment

end Work

end
end Landau.Sharp
