module
public import Sharp.Poly28Row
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

def cost (L : Fin d → Space d) (M N p : Space d) (c u : ℝ) (T : Space d) :=
  ∑ i, (p i * (c*M i+u*N i)^2 / (2*M i) + (1/order d)*c^2/2 * rowSq L p i * T i)

def part (L : Fin d → Space d) (M : Space d) (f : Scalar d) (x : Space d) :=
  heat M f x + ∑ i, ((1/order d)*x i*(∑ j, L i j*rot i j (D j f) x) -
    drift L i*x i*D i f x)

def gradWork (M p q : Space d) (f : Scalar d) (x : Space d) :=
  ∑ i, (slope p i * (D i f x)^2 + 2*(1/p i) * D i f x *
    (Velocity.backward M (D i f) x - D i (Velocity.backward M f) x + q i*x i) +
    2*(1/p i)*form M (D i f) x)

theorem sum_bound (hd : 2 ≤ d) {M p : Space d} {L : Fin d → Space d}
    (hM : ∀ i, 0 < M i) (hp : ∀ i, 0 < p i) (hL : ∀ i, L i i = 0)
    (N : Space d) (c u : ℝ) (x g h : Space d) (z : Fin d → Space d)
    (hz : ∀ i, z i i = 0) :
    2*c*((∑ i, M i * h i) + ∑ i, ((1/order d)*x i*(∑ j, L i j*z i j) -
          drift L i*x i*g i)) + 2*u*(∑ i, N i * h i) ≤
      (∑ i, (slope p i*(g i)^2 + 2*(1/p i)*g i*
        (2*g i-2*(1/order d)*(∑ j, z i j)+force L p c i*x i))) +
      (∑ i, ((2*(1/p i)*M i)*(h i)^2 +
        (2*(1/order d))*(∑ j, (1/p j)*(z i j)^2))) +
      cost L M N p c u (fun i => (x i)^2) := by
  rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    cost,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := heat_square (a:=c*M i+u*N i) (g:=h i) (hM i) (hp i)
  have hr := row_bound hd hp (hL i) (hz i) (g i) (x i) c
  linear_combination hh + hr

/-- The pointwise differential comparison. The generator in the
time derivative of the test always uses every angular pair. -/
theorem local_bound (hd : 2 ≤ d) {M p : Space d} {L : Fin d → Space d}
    (hM : ∀ i, 0 < M i) (hp : ∀ i, 0 < p i) (hL : ∀ i, L i i = 0)
    (N : Space d) (c u : ℝ) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    2*c*part L M f x + 2*u*heat N f x ≤
      gradWork M p (force L p c) f x + cost L M N p c u (fun i => (x i)^2) := by
  have h := sum_bound hd hM hp hL N c u x (fun i => D i f x)
    (fun i => D i (D i f) x) (fun i j => rot i j (D j f) x) (by intro i; simp [rot])
  have hk := retain_weighted hd (M:=M) (W:=fun i => 1/p i)
    (fun i => (hM i).le) (fun i => one_div_nonneg.mpr (hp i).le) f x
  unfold gradWork
  simp_rw [fun i => commuted hd M hf x i]
  rw [Finset.sum_add_distrib]
  exact h.trans (add_le_add (add_le_add le_rfl hk) le_rfl)

#print axioms sum_bound
#print axioms local_bound

end Dual

end
end Landau.Sharp
