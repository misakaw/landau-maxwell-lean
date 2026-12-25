module
public import Sharp.ThermalSource
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {u : Space d → ℝ} {t r l K : ℝ}

/-- Control of the source at a regular slice by its own Fisher information. -/
theorem band_rate [IsProbabilityMeasure (law u)] (hd : 2 ≤ d)
    (h : Regular u) (M : Space d) (ht : 0 ≤ t)
    (hr : 0 ≤ r) (hr' : r < 1) (hl : 0 ≤ l) (hk : 0 ≤ K)
    (hb : 3*(d:ℝ)*r + (r+l)/2 ≤ order d * K)
    (hm : ∀ i, 1-r*thermalFactor d t ≤ M i)
    (hM : ∀ i, M i ≤ 1+l*thermalFactor d t) :
    phi u M (order d)/2 + production u M (order d) +
        production u M (order d)^2/(d:ℝ) ≤
      K*thermalFactor d t/(1-r*thermalFactor d t) * (production u M (order d) + d) := by
  let R := thermalFactor d t
  let q := order d
  have hq : 0 < q := order_pos hd
  have hR : 0 < R := thermalFactor_pos _ _
  have ha : 0 < 1-r*R := by
    linarith only [hr',mul_le_mul_of_nonneg_left (show R ≤ 1 from thermalFactor_le hd ht) hr]
  have h₀ := regular_rate M q hd h rfl ha.le
    (show 0 ≤ (r+l)*R by positivity) (fun i => ha.trans_le (hm i)) hm
    (fun i => by dsimp [R]; linarith only [hM i])
  have hi (i : Fin d) : 0 ≤ info u i := energy_nonneg _ _
  have hf : (1-r*R)*(∑ i, info u i) ≤ production u M q + d := by
    have hsum : (1-r*R)*(∑ i, info u i) ≤ ∑ i, M i * info u i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hm i) (hi i)
    have hj : 0 ≤ Rotation.vMean u := div_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => energy_nonneg _ _) (by norm_num)
    unfold production fisher
    linarith only [hsum,div_nonneg hj hq.le]
  have hsum : (∑ i, (1-M i)*info u i) ≤ r*R*(∑ i, info u i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (by unfold R; linarith only [hm i]) (hi i)
  refine h₀.trans ?_
  calc
    _ ≤ K * R * (∑ i, info u i) := by
      change 3*(d:ℝ)*r + (r+l)/2 ≤ q*K at hb
      have h1 := mul_le_mul_of_nonneg_right hb
        (mul_nonneg hR.le (Finset.sum_nonneg (s := Finset.univ) fun i _ => hi i))
      field_simp
      linarith only [h1, mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) d)]
    _ = K*R/(1-r*R) * ((1-r*R)*(∑ i, info u i)) := by
      rw [← mul_assoc,div_mul_cancel₀ _ ha.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hf (div_nonneg (mul_nonneg hk hR.le) ha.le)

#print axioms band_rate
end
end Landau.Sharp
