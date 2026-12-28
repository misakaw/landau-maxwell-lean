module
public import Sharp.TiltMixed28Discrete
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
variable {n : ℕ} {w : Fin n → ℝ} {X : Type*} {R g S : Fin n → X → ℝ} {x : X}

def obs (w : Fin n → ℝ) (R S : Fin n → X → ℝ) (x : X) :=
  -AngleMix.posterior w R S x

def noise (w : Fin n → ℝ) (R g S : Fin n → X → ℝ) (i : Fin n) (x : X) :=
  g i x*obs w R S x + AngleMix.posterior w R (fun k v => g k v*S k v) x

theorem Positive.centered (h : Positive w R x) (S : Fin n → X → ℝ) (c : ℝ) :
    density w R x*(obs w R S x+c)^2 ≤ numerator w R (fun i u => (S i u-c)^2) x := by
  let := h.prob
  rw [h.numerator_eq]
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  have hh := jensen _ (show MemLp (fun i => S i x-c) 2 (bayes w R x) from discrete_lp _ _)
  have hl : MemLp (fun i => S i x) 2 (bayes w R x) := discrete_lp _ _
  rw [integral_sub (hl.integrable (by norm_num)) (integrable_const c), integral_const,probReal_univ,one_smul, h.expect] at hh
  exact le_trans (le_of_eq (by unfold obs;ring)) hh

theorem Positive.noise_eq (h : Positive w R x) (g S : Fin n → X → ℝ) (i : Fin n) :
    noise w R g S i x =
      fluctuation (bayes w R x) (fun j => g j x) (fun j => S j x) i := by
  unfold fluctuation noise obs
  rw [h.expect (fun j u => g j u*S j u),h.expect S]
  ring

def square (a : ℝ) (g S : Fin n → X → ℝ) (i : Fin n) (x : X) :=
  (a*(g i x)^2+(S i x)^2)^2

theorem Positive.noise_sq (h : Positive w R x) (g S : Fin n → X → ℝ) (ha : 0 ≤ a) :
    4*a*numerator w R (fun i v => (noise w R g S i v)^2) x ≤ numerator w R (square a g S) x := by
  let := h.prob
  rw [h.numerator_eq,h.numerator_eq,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  simp_rw [h.noise_eq g S]
  exact square_bound (discrete_lp _ _) (discrete_lp _ _) ha (discrete_lp _ _)

#print axioms Positive.centered
#print axioms Positive.noise_sq

end TiltMixed

end
end Landau.Sharp
