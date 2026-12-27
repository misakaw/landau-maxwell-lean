module
public import Sharp.ChordVariance
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

/-- A direct algebraic substitute for spectral calculus. -/
theorem weighted_sq {A L : ℝ} (hA : 0 < A) (hL : 0 < L) (x y : ℝ) :
    (A*x+y)^2 ≤ A*(A+L)*x^2 + (A+L)/L*y^2 := by
  field_simp
  linarith only [mul_nonneg hA.le (sq_nonneg (L*x-y))]

theorem dual_sub (h : ℝ) (a : Event d) (x y : Space d) (b : ℝ) :
    dual h a (x-b • y) = dual h a x - b • dual h a y := by
  apply eq_sub_iff_add_eq.mpr
  simp only [dual,← turn_smul,← turn_add,sub_add_cancel]

theorem energy_split {M : ℝ → Space d} (hh : 0 ≤ h)
    (hm : ∀ t, 0 ≤ t → ∀ i, 0 ≤ M t i) {A L : ℝ} (hA : 0 < A) (hL : 0 < L)
    (w : History d) (x p : Space d) :
    energyOf M h w x ≤ A*(A+L)*energyOf M h w p +
      (A+L)/L*energyOf M h w (x-A • p) := by
  induction w generalizing x p with
  | nil => simp [energyOf]
  | cons a w ih =>
    rw [energyOf,energyOf,energyOf,dual_sub]
    have he := ih (dual h a x) (dual h a p)
    let v := shift (M (w.length*h)) h a
    have hp := weighted_sq hA hL (pairV p v) (pairV (x-A • p) v)
    have hi : A * pairV p v + pairV (x-A • p) v = pairV x v := by
      rw [pair_comm (x-A • p),pair_sub,pair_smul,pair_comm v x,pair_comm v p]
      ring
    rw [hi] at hp
    simp only [input_formula (hm (w.length*h) (by positivity)) hh]
    unfold v at hp
    linarith only [hp,he]

#print axioms energy_split

end Chord

end
end Landau.Sharp
