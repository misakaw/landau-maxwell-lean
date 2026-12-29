module
public import Sharp.Turn29CenterBlock
public import Sharp.Coupon28Trace
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Turn

namespace Center
open Landau.Sharp.Dual.Turn.Frame
variable {d n : ℕ} {x z M p : Space d} {f : Scalar d} {i j k : Fin d}
  {ν : Curve d} {t s a b T r P : ℝ}

def transverse (k : Fin d) (z : Space d) :=
  ∑ i, if i = k then (0:ℝ) else (z i)^2

def angular (k : Fin d) (z : Space d) :=
  4*(1/order d)*(4*(order d-1)*transverse k z)

def extraRate (k : Fin d) (M z : Space d) :=
  pairs k (contrast M) + angular k z

def Factors (d : ℕ) : Prop :=
  (∀ (f : Scalar d), ContDiff ℝ ∞ f → ∀ (z x : Space d) (i j : Fin d),
    (z i*axis f x j-z j*axis f x i)^2 ≤ factor z x i j * area f x) ∧
  (∀ (k : Fin d) (z x : Space d), pairs k (factor z x) ≤
    4*(order d-1)*transverse k z)

theorem rate_lower (hd : 2 ≤ d) (hf : Factors d)
    (hm : ∀ l, 0 < M l) (ht : 0 ≤ t) (hD : pairs k (contrast M) ≤ b)
    (p z : Space d) (P r T : ℝ) {f : Family d}
    (h : ∀ a, ContDiff ℝ ∞ (f a)) (x : Space d) :
    0 ≤ rate k M p z P r T t f x + (P*r)^2*(b + angular k z) := by
  let R := fun i j => slopeAt M (drift p z i j r T t) z i j (P*r) t (f (i,j)) x
  have hu : 0 ≤ pairs k (fun i j => R i j +
      (P*r)^2*(contrast M i j + 4*(1/order d)*factor z x i j)) :=
    pairs_nonneg fun i j _ => direct hd hm ht i j z _ x (P*r) _ (hf.1 _ (h (i,j)) z x i j)
  rw [pairs_add,pairs_scale,pairs_add,pairs_scale] at hu
  exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add hD (mul_le_mul_of_nonneg_left (hf.2 k z x)
      (by have := order_pos hd; positivity))) (sq_nonneg _)))

theorem energy_start (k : Fin d) (p z : Space d) (P r T : ℝ) (f : Family d) :
    0 ≤ energy k p z P r T 0 f z := by
  refine pairs_nonneg fun i j _ => ?_
  simp only [score,centered,rot,mul_zero,Real.exp_zero,one_mul,sub_self,sub_zero]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

structure Given (M : ℝ → Space d) (ν : Curve d) (k : Fin d) (z : Space d)
    (T B : ℝ) : Prop where
  dim : 2 ≤ d
  frame : Factors d
  law : Law M ν
  prob : ∀ s, 0 ≤ s → IsProbabilityMeasure (ν s)
  initial : ν 0 = Measure.dirac z
  continuous : ∀ i, ContinuousOn (fun s => M s i) (Icc 0 T)
  positive : ∀ s ∈ Ioc 0 T, ∀ i, 0 < M s i
  charge : ∀ s ∈ Ioc 0 T, pairs k (contrast (M s)) ≤ B

def total (ν : Curve d) (k : Fin d) (p z : Space d) (P r T B t : ℝ)
    (f : Family d) :=
  t*((P*r)^2*(B+angular k z)) + ∫ x, energy k p z P r T t f x ∂ν t

#print axioms rate_lower
#print axioms energy_start

end Center
end Turn
end Dual
end
end Landau.Sharp
