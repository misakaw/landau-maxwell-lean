module
public import Sharp.TiltMixed28Angular
public import Sharp.TiltMixed28Expected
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

variable {m n : ℕ} {p A Z : Fin m → ℝ} {D y l : ℝ} {w : Fin n → ℝ}
    {V W : ℝ → Fin n → Fin 2 → ℝ} {B : Fin n → Angular}

structure RotationData (B : Fin n → Angular) (V W : ℝ → Fin n → Fin 2 → ℝ) (s : ℝ) : Prop where
  firstV : ∀ i, V s i 0 = (B i).g
  secondV : ∀ i, V s i 1 = s*(B i).q
  firstW : ∀ i, W s i 0 = (B i).u
  secondW : ∀ i, W s i 1 = (B i).v

def pathCost (w : Fin n → ℝ) (B : Fin n → Angular) (s l b c D y : ℝ) : ℝ :=
  ∑ i, w i*(B i).cost s l b c D y

theorem Labels.cost (hh : Labels p A Z D y) (hl : l^2 = y)
    (hB : RotationData B V W s) (w : Fin n → ℝ) (b c : ℝ) :
    ∑ k, p k*costSum w V W s l (Z k) c (fun i => (B i).q)
        (fun i => (B i).component s b (A k) (Z k)) =
      y*pathCost w B s l b c D y := by
  simp only [costSum,Finset.mul_sum,pathCost,hB.firstV,hB.firstW,hB.secondW]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm y (w i),← hh.angular hl,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem joint_bound {C : Fin m → ℝ} (hh : Labels p A Z D y) (hl : l^2 = y)
    (hB : RotationData B V W s) (b c : ℝ)
    (hk : ∀ k, 2*l*Z k*C k ≤ costSum w V W s l (Z k) c (fun i => (B i).q)
        (fun i => (B i).component s b (A k) (Z k))) :
    2*l*(∑ k, p k*(Z k*C k)) ≤ y*pathCost w B s l b c D y := by
  rw [← hh.cost hl hB,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (hk k) (hh.nonneg k))

#print axioms joint_bound

end TiltMixed

end
end Landau.Sharp
