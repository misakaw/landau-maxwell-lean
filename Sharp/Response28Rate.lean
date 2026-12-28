module
public import Sharp.Response28Projection
public import Sharp.Energy28Labels
public import Sharp.ChordSlopes
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk Landau.Velocity.Atom
open MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Dual
namespace Ray

variable {d : ℕ} [NeZero d] {μ : Measure (Space d)} {k i : Fin d} {t : ℝ}

/-- The number of coordinates other than a fixed coordinate. -/
def responseQ (d : ℕ) : ℝ := order d

/-- Reciprocal transverse-coordinate count. -/
def responseBeta (d : ℕ) : ℝ := (responseQ d)⁻¹

def responseChi (k i : Fin d) : ℝ := if i = k then 0 else 1

def responseResidual (μ : Measure (Space d)) (k : Fin d) (t : ℝ) : Space d :=
  fun i => Jpool μ k t i - responseChi k i * meanSq μ t i

theorem responseQ_eq_dim_sub_one (d : ℕ) : responseQ d = (d : ℝ) - 1 := by
  rfl

theorem responseBeta_eq_inv_order (d : ℕ) : responseBeta d = 1 / order d := by
  simp [responseBeta, responseQ]

omit [NeZero d] in
theorem meanSq_hasDerivAt (μ : Measure (Space d)) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun s => meanSq μ s i) (-4 * meanSq μ t i) t := by
  have h := ((((hasDerivAt_id' t).const_mul (-2)).exp).pow 2).mul_const
    (Velocity.diagonal μ i)
  apply h.congr_deriv
  unfold meanSq
  ring

omit [NeZero d] in
private theorem jpool_eq_evolve (μ : Measure (Space d)) (k : Fin d)
    (s : ℝ) (i : Fin d) :
    Jpool μ k s i =
      evolve (fun j => if j = k then 0 else Velocity.diagonal μ j) 0 (-s) i := by
  unfold Jpool evolve
  simp only [sub_zero]
  rw [show (-2*s) = 2 * (-s) by ring,
    show (-(fast d)*s) = fast d * (-s) by ring]

omit [NeZero d] in
theorem Jpool_hasDerivAt (hd : 2 ≤ d) (μ : Measure (Space d)) (k i : Fin d) (t : ℝ) :
    HasDerivAt (fun s => Jpool μ k s i)
      (-4 * Jpool μ k t i + 2 * responseBeta d * others (Jpool μ k t) i) t := by
  let p : Space d := fun j => if j = k then 0 else Velocity.diagonal μ j
  have heq (s : ℝ) (j : Fin d) : Jpool μ k s j = evolve p 0 (-s) j := by
    simpa only [p] using jpool_eq_evolve μ k s j
  have hev := (evolve_deriv hd p 0 (-t) i).comp t (hasDerivAt_neg t)
  have hbase : HasDerivAt (fun s => evolve p 0 (-s) i)
      (-(4 * evolve p 0 (-t) i - 2 * (1/order d) * others (evolve p 0 (-t)) i)) t := by
    simpa only [Function.comp_def, mul_neg_one] using hev
  have hJ : HasDerivAt (fun s => Jpool μ k s i)
      (-(4 * evolve p 0 (-t) i - 2 * (1/order d) * others (evolve p 0 (-t)) i)) t :=
    hbase.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s => heq s i))
  apply HasDerivAt.congr_deriv hJ
  have hvec : Jpool μ k t = fun j => evolve p 0 (-t) j := funext (heq t)
  rw [hvec, responseBeta_eq_inv_order]
  ring

omit [NeZero d] in
theorem responseResidual_hasDerivAt (hd : 2 ≤ d) (μ : Measure (Space d))
    (k i : Fin d) (t : ℝ) :
    HasDerivAt (fun s => responseResidual μ k s i)
      (-4 * responseResidual μ k t i +
        2 * responseBeta d * others (Jpool μ k t) i) t := by
  have hJ := Jpool_hasDerivAt hd μ k i t
  have hB := (meanSq_hasDerivAt μ i t).const_mul (responseChi k i)
  apply (hJ.sub hB).congr_deriv
  unfold responseResidual
  rw [responseBeta_eq_inv_order]
  ring

omit [NeZero d] in
theorem Jpool_initial (μ : Measure (Space d)) (k i : Fin d) :
    Jpool μ k 0 i = responseChi k i * Velocity.diagonal μ i := by
  by_cases hik : i = k
  · subst i
    simp [Jpool, responseChi]
  · simp [Jpool, responseChi, hik]

omit [NeZero d] in
theorem responseResidual_initial (μ : Measure (Space d)) (k i : Fin d) :
    responseResidual μ k 0 i = 0 := by
  rw [responseResidual, Jpool_initial]
  simp [meanSq]

omit [NeZero d] in
theorem Jpool_slope_limit (hd : 2 ≤ d) (μ : Measure (Space d)) (k i : Fin d) :
    Tendsto (fun s => (Jpool μ k s i - Jpool μ k 0 i) / s)
      (𝓝[>] (0:ℝ))
      (𝓝 (-4 * Jpool μ k 0 i +
        2 * responseBeta d * others (Jpool μ k 0) i)) := by
  let f : ℝ → ℝ := fun s => Jpool μ k s i - Jpool μ k 0 i
  have hf0 : f 0 = 0 := by simp [f]
  have hdf : HasDerivAt f
      (-4 * Jpool μ k 0 i +
        2 * responseBeta d * others (Jpool μ k 0) i) 0 := by
    simpa [f] using (Jpool_hasDerivAt hd μ k i 0).sub_const (Jpool μ k 0 i)
  simpa [f] using Chord.first_limit hf0 hdf

omit [NeZero d] in
theorem responseResidual_slope_limit (hd : 2 ≤ d)
    (μ : Measure (Space d)) (k i : Fin d) :
    Tendsto (fun s => responseResidual μ k s i / s) (𝓝[>] (0:ℝ))
      (𝓝 (2 * responseBeta d * others (Jpool μ k 0) i)) := by
  have hD := responseResidual_hasDerivAt hd μ k i 0
  have hD' : HasDerivAt (fun s => responseResidual μ k s i)
      (2 * responseBeta d * others (Jpool μ k 0) i) 0 := by
    apply HasDerivAt.congr_deriv hD
    rw [responseResidual_initial]
    ring
  simpa only [responseResidual_initial, sub_zero] using
    Chord.first_limit (responseResidual_initial μ k i) hD'

end Ray
end Dual
end
end Landau.Sharp
