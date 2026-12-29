module
public import Sharp.SplitHeat29Weak
public import Sharp.Spin29WeakControl
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Dual

/-- The L² polynomial approximation data needed when evaluating the weak
angular functional at the score itself. The two limits follow from L²
density, Cauchy–Schwarz, and continuity of the L² norm. -/
structure PolynomialScoreApproximation {d : ℕ} (μ : Measure (Space d))
    (g : Space d → ℝ) where
  test : ℕ → Space d → ℝ
  polynomial : ∀ n, ∃ k, Poly k (test n)
  pairing_limit : Tendsto (fun n => ∫ x, test n x*g x ∂μ) atTop
    (𝓝 (∫ x, g x^2 ∂μ))
  square_limit : Tendsto (fun n => ∫ x, (test n x)^2 ∂μ) atTop
    (𝓝 (∫ x, g x^2 ∂μ))

/-- Polynomial weak duality controls the full squared angular score once
the score lies in the L² closure of scalar polynomial tests. `TagFields.test`
identifies the polynomial functional with pairing against the score. -/
theorem angular_fisher_of_polynomial_dual {d : ℕ} {u : Space d → ℝ}
    [IsProbabilityMeasure (law u)] {i j : Fin d} {K : ℝ}
    (hu : TagFields u) (ht : Tails (law u))
    (hweak : ∀ {n : ℕ} (f : Space d → ℝ), Poly n f →
      (∫ x, rot i j f x ∂law u)^2 ≤ K*(∫ x, (f x)^2 ∂law u))
    (ha : PolynomialScoreApproximation (law u) (rot i j u)) :
    ∫ x, (rot i j u x)^2 ∂law u ≤ K := by
  let g : Space d → ℝ := rot i j u
  have hg : MemLp g 2 (law u) := by
    change MemLp (rot i j u) 2 (law u)
    exact hu.field (.inr (i,j))
  have hq : 0 ≤ ∫ x, g x^2 ∂law u := integral_nonneg fun x => sq_nonneg (g x)
  have hseq : ∀ n, (∫ x, ha.test n x*g x ∂law u)^2 ≤
      K*(∫ x, (ha.test n x)^2 ∂law u) := by
    intro n
    obtain ⟨k,hk⟩ := ha.polynomial n
    have hmem : MemLp (ha.test n) 2 (law u) :=
      (memLp_two_iff_integrable_sq hk.smooth.continuous.aestronglyMeasurable).mpr
        (ht.poly (hk.pow 2))
    have hderiv : Integrable (rot i j (ha.test n)) (law u) :=
      ht.poly (hk.spin i j)
    have htag := hu.test (MeasurePreserving.id _) (.inr (i,j)) hk.smooth hmem hderiv
    have hid : (∫ x, rot i j (ha.test n) x ∂law u) =
        -(∫ x, ha.test n x*g x ∂law u) := by
      calc
        _ = pairing (law u) (rot i j (ha.test n)) := rfl
        _ = ∫ x, ha.test n x*tagScore id u (.inr (i,j)) x ∂law u := htag.value.symm
        _ = -(∫ x, ha.test n x*g x ∂law u) := by
          have hpoint : ∀ x, tagScore id u (.inr (i,j)) x = -g x := by
            intro x
            simp [tagScore, X, direction, Direction.act, rot, g]
          have hfun : (fun x => ha.test n x*tagScore id u (.inr (i,j)) x) =
              (fun x => -(ha.test n x*g x)) := by
            funext x
            rw [hpoint x]
            ring
          rw [hfun, integral_neg]
    have hw := hweak (ha.test n) hk
    rw [hid] at hw
    simpa only [neg_sq] using hw
  have hle := le_of_tendsto_of_tendsto
    (ha.pairing_limit.pow 2) (ha.square_limit.const_mul K)
    (Eventually.of_forall hseq)
  have hqK : (∫ x, g x^2 ∂law u)^2 ≤ K*(∫ x, g x^2 ∂law u) := by
    simpa using hle
  by_cases hz : ∫ x, g x^2 ∂law u = 0
  · have hK : 0 ≤ K := by
      have hconst := hweak (fun _ => (1:ℝ)) (Poly.const 0 1)
      have hrot : rot i j (fun _ => (1:ℝ)) = fun _ => 0 := by
        funext x
        simp [rot, D_const]
      rw [hrot] at hconst
      simpa [integral_const, probReal_univ] using hconst
    simpa [g, hz] using hK
  · have hqpos : 0 < ∫ x, g x^2 ∂law u := lt_of_le_of_ne hq (Ne.symm hz)
    have hK : ∫ x, g x^2 ∂law u ≤ K := by nlinarith [hqK, hqpos]
    simpa [g] using hK

end Dual
end
end Landau.Sharp
