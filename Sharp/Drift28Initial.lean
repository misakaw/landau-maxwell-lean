module
public import Sharp.Drift28Gauge
public import Sharp.Ray28Action
public import Sharp.Response28Moments
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

namespace Delta.Gauge

open Landau.Velocity.Walk

variable [NeZero d] {ι : Type*} [Fintype ι]
  {G : Gauge} {A : Scheme d} {T : ℝ} {k : Fin d}

def value (G : Gauge) (A : Scheme d) (μ : Measure (Space d)) (z v : Space d)
    (t : ℝ) (f : Scalar d) :=
  Ray.expect μ z t (G.energy A t f) - 2*G.κ * Ray.action μ z v t f

def total (G : Gauge) (A : Scheme d) (B : Cloud ι d) (k : Fin d)
    (C : ℝ → ℝ) (t : ℝ) (f : ι → Scalar d) :=
  C t + ∑ i, B.p i * G.value A B.start (B.z i) (Shift.off k (B.z i)) t (f i)

def entry (G : Gauge) (p v : Space d) := ∑ i, p i * (G.κ * v i)^2

def start (G : Gauge) (p : Space d) (μ : Measure (Space d)) (k : Fin d) :=
  ∑ i, p i * G.κ^2 * (if i=k then 0 else Velocity.diagonal μ i)

theorem single (p x y : ℝ) (hp : 0 < p) :
    0 ≤ p*x^2 + ((1/p)*y^2 - 2*x*y) := by
  apply nonneg_of_mul_nonneg_left _ hp
  field_simp
  nlinarith only [sq_nonneg (p*x-y)]

theorem initial (h : G.Valid A T) (hv : A.Valid T) (ht : 0 ≤ T) (μ : Measure (Space d))
    (z v : Space d) (hf : Poly n f) :
    0 ≤ G.entry (A.p 0) v + G.value A μ z v 0 f := by
  rw [value,Ray.expect_zero,Ray.action,(Ray.action_zero μ z v hf).deriv,
    energy,h.initial,Scheme.energy,budget,hv.initial]
  simp only [mul_zero,zero_mul,sub_zero,entry,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  rw [show 2*G.κ*(v i*Velocity.D i f z) = 2*(G.κ*v i)*Velocity.D i f z by ring]
  exact single _ _ _ (hv.weights 0 ⟨le_rfl,ht⟩ i)

omit [NeZero d] in
theorem pool_entry (G : Gauge) (p : Space d) (B : Cloud ι d) (k : Fin d) :
    (∑ j, B.p j * G.entry p (Shift.off k (B.z j))) =
      G.start p B.start k := by
  simp only [entry,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i=k
  · subst i
    simp [Shift.off,e]
  rw [ite_eq_right hi,B.diagonal_start,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : Shift.off k (B.z j) i = B.z j i := by
    simp [Shift.off,e,Ne.symm hi]
  rw [he]
  ring

theorem total_zero (h : G.Valid A T) (hv : A.Valid T) (ht : 0 ≤ T) (B : Cloud ι d)
    {C : ℝ → ℝ} (hc : G.start (A.p 0) B.start k ≤ C 0) (f : ι → Scalar d)
    (hf : ∀ i, Poly n (f i)) :
    0 ≤ G.total A B k C 0 f := by
  have he := Finset.sum_nonneg (s:=Finset.univ) fun i _ =>
    mul_nonneg (B.positive i).le (initial h hv ht B.start (B.z i)
      (Shift.off k (B.z i)) (hf i))
  simp only [mul_add,Finset.sum_add_distrib,pool_entry] at he
  exact he.trans (add_le_add hc le_rfl)

#print axioms total_zero

end Delta.Gauge

end Dual

end
end Landau.Sharp
