module
public import Sharp.TiltMixed28Envelope
public import Sharp.AngleMix28Differential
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

def firstTerm (w : Fin n → ℝ) (R : ℝ → Fin n → Point2 → ℝ)
    (W : ℝ → Fin n → Fin 2 → ℝ) (S : ℝ → Fin n → Point2 → Fin 2 → ℝ)
    (s : ℝ) (x : Point2) : ℝ :=
  numerator w (R s) (fun i x => dot2 (W s i) (observedNegativeScore w R S s x)) x

def secondTerm (w : Fin n → ℝ) (R : ℝ → Fin n → Point2 → ℝ)
    (V : ℝ → Fin n → Fin 2 → ℝ) (S : ℝ → Fin n → Point2 → Fin 2 → ℝ)
    (T : ℝ → Fin n → Point2 → ℝ) (s : ℝ) (x : Point2) : ℝ :=
  numerator w (R s) (fun i x => T s i x*dot2 (V s i) (observedNegativeScore w R S s x)) x

def thirdTerm (w : Fin n → ℝ) (R : ℝ → Fin n → Point2 → ℝ)
    (V : ℝ → Fin n → Fin 2 → ℝ) (S : ℝ → Fin n → Point2 → Fin 2 → ℝ)
    (T : ℝ → Fin n → Point2 → ℝ) (s : ℝ) (x : Point2) : ℝ :=
  jointPosteriorProduct w (R s) (T s) (velocityScore V S s) x

theorem transverse_score (hq : ∀ i, V s i 1 = s*q i) :
    AngleMix.posterior w (R s) (velocityScore V S s) x =
      AngleMix.posterior w (R s) (fun i y => V s i 0*S s i y 0) x +
        s*AngleMix.posterior w (R s) (fun i y => q i*S s i y 1) x := by
  simp only [posterior_eq_sum_weights,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold velocityScore dot2
  rw [Fin.sum_univ_two,hq]
  ring

def totalCost (w : Fin n → ℝ) (R : ℝ → Fin n → Point2 → ℝ)
    (V W : ℝ → Fin n → Fin 2 → ℝ) (S : ℝ → Fin n → Point2 → Fin 2 → ℝ)
    (T : ℝ → Fin n → Point2 → ℝ) (s l z : ℝ) (q : Fin n → ℝ)
    (c : Point2 → ℝ) (x : Point2) : ℝ :=
  numerator w (R s) (fun i y => envelope s l z (c y) (W s i 0) (W s i 1) (T s i y)
    (V s i 0) (q i) (S s i y 0) (S s i y 1)) x

theorem component_estimate (h : Positive w (R s) x)
    (W : ℝ → Fin n → Fin 2 → ℝ) (S : ℝ → Fin n → Point2 → Fin 2 → ℝ)
    (T : ℝ → Fin n → Point2 → ℝ) (hs : 0 ≤ s) (hq : ∀ i, V s i 1 = s*q i)
    (l z : ℝ) (c : Point2 → ℝ) :
    2*l*z*(firstTerm w R W S s x + secondTerm w R V S T s x + thirdTerm w R V S T s x) ≤
      totalCost w R V W S T s l z q c x := by
  apply le_trans _ (h.envelope_le (fun i _ => W s i 0) (fun i _ => W s i 1)
    (T s) (fun i _ => V s i 0) (fun i _ => q i)
    (fun i y => S s i y 0) (fun i y => S s i y 1) l z c hs)
  apply le_of_eq
  congr 1
  simp only [firstTerm,secondTerm,thirdTerm,numerator,jointPosteriorProduct,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [localScore,noise,obs,dot2,Fin.sum_univ_two,observedNegativeScore,
    hq i,transverse_score hq]
  ring

#print axioms component_estimate

end TiltMixed

end
end Landau.Sharp
