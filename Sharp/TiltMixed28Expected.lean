module
public import Sharp.TiltMixed28Moments
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace TiltMixed

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}

open AngleMix

variable {n : ℕ} {w : Fin n → ℝ} {R : ℝ → Fin n → Point2 → ℝ}
    {V W : ℝ → Fin n → Fin 2 → ℝ}
    {S : ℝ → Fin n → Point2 → Fin 2 → ℝ}
    {T : ℝ → Fin n → Point2 → ℝ} {x : Point2} {q : Fin n → ℝ}

variable {m : Measure Point2} {M : Fin n → Moments}

def costSum (w : Fin n → ℝ) (V W : ℝ → Fin n → Fin 2 → ℝ)
    (s l z c : ℝ) (q : Fin n → ℝ) (M : Fin n → Moments) : ℝ :=
  ∑ i, w i*averaged s l z c (W s i 0) (W s i 1) (V s i 0) (q i) (M i)

theorem cost_mean
    (h : ∀ i, Evaluates m (R s i) (fun x => S s i x 0) (fun x => S s i x 1)
      (fun x => x 1) (T s i) (M i))
    (w : Fin n → ℝ) (V W : ℝ → Fin n → Fin 2 → ℝ) (l z c : ℝ) (q : Fin n → ℝ) :
    Mean m (costSum w V W s l z c q M)
      (totalCost w R V W S T s l z q (fun x => c*x 1)) := by
  have hi := Mean.univ (fun i =>
    ((h i).average s l z c (W s i 0) (W s i 1) (V s i 0) (q i)).scale (w i))
  apply hi.congr
  intro x
  unfold totalCost numerator
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (mul_assoc _ _ _).symm

theorem expected_bound (h : ∀ᵐ x ∂m, Positive w (R s) x)
    (hs : 0 ≤ s) (hq : ∀ i, V s i 1 = s*q i) (l z c : ℝ)
    (ha : Integrable (firstTerm w R W S s) m)
    (hb : Integrable (secondTerm w R V S T s) m)
    (hc : Integrable (thirdTerm w R V S T s) m)
    (he : ∀ i, Evaluates m (R s i) (fun x => S s i x 0) (fun x => S s i x 1)
      (fun x => x 1) (T s i) (M i)) :
    2*l*z*mixedScoreValue m w R V W S T s ≤ costSum w V W s l z c q M := by
  have hm := cost_mean he w V W l z c q
  exact (integrated h hs hq l z (fun x => c*x 1) ha hb hc hm.integrable).trans_eq hm.value

#print axioms expected_bound

end TiltMixed

end
end Landau.Sharp
