module
public import Sharp.SplitHeat29OrbitLimit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular
variable {n m l : ℕ} {f g : Space d → ℝ} {i j k : Fin d}

namespace SplitHeat
open Turn

namespace Orbit

variable {p M I : Space d} {c u : ℝ}

theorem dirichlet_poly (p : Space d) (hf : Poly n f) : Poly (n*2) (dirichlet p f) :=
  Poly.sum (F:=fun i x => (1/p i)*(D i f x)^2) Finset.univ fun i _ =>
    ((hf.dx i).pow 2).smul _

theorem current_charge (ht : Tails μ) (hi : ScoreBound μ i (I i)) (hp : ∀ i, 0 < p i)
    (hf : Poly n f) (j : Fin d) (a : ℝ) :
    0 ≤ (∫ x, dirichlet p f x ∂μ) +
      4*a*(∫ x, D i (D j f) x ∂μ) + 4*a^2*p j*I i := by
  have hh := hi (hf.dx j) (-2*a) (p j) (hp j)
  have hx : (1/p j)*(∫ x, (D j f x)^2 ∂μ) ≤ ∫ x, dirichlet p f x ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono ((ht.poly ((hf.dx j).pow 2)).const_mul _)
      (ht.poly (dirichlet_poly p hf)) ?_
    intro x
    exact Finset.single_le_sum (f:=fun k => 1/p k*(D k f x)^2)
      (fun k _ => mul_nonneg (one_div_pos.mpr (hp k)).le (sq_nonneg _)) (Finset.mem_univ j)
  linarith only [hh,hx]

def scatter (k : Fin d) (M p I : Space d) (u : ℝ) :=
  (1/order d)*∑ i, ∑ j, missing k i j * (4*(u*(M i-M j))^2*p j*I i)

def mixed (k : Fin d) (M : Space d) (f : Scalar d) (x : Space d) :=
  (1/order d)*∑ i, ∑ j, missing k i j * (M i-M j) * D i (D j (rot i j f)) x

theorem mixed_poly (k : Fin d) (M : Space d) (hf : Poly n f) : Poly n (mixed k M f) := by
  unfold mixed
  refine Poly.smul _ (Poly.sum (F:=fun i x =>
    ∑ j, missing k i j * (M i-M j) * D i (D j (rot i j f)) x) Finset.univ fun i _ => ?_)
  exact Poly.sum (F:=fun j x => missing k i j * (M i-M j) * D i (D j (rot i j f)) x)
    Finset.univ fun j _ => ((((hf.spin i j).dx j).dx i).smul _)

theorem cold_poly (k : Fin d) (hf : Poly n f) : Poly n (coldAction k f) := by
  unfold coldAction
  refine Poly.smul _ (Poly.sum (F:=fun i x =>
    ∑ j, missing k i j * rot i j (rot i j f) x) Finset.univ fun i _ => ?_)
  exact Poly.sum (F:=fun j x => missing k i j * rot i j (rot i j f) x)
    Finset.univ fun j _ => (((hf.spin i j).spin i j).smul _)

#print axioms current_charge
#print axioms mixed_poly

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
