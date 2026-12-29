module
public import Sharp.SplitHeat29Flux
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

variable {M p : Space d} {c u v : ℝ}

variable {I : Space d}

theorem heat_poly (F : Space d) (hf : Poly n f) : Poly n (heat F f) :=
  Poly.sum (F:=fun i x => F i*D i (D i f) x) _ fun i _ => ((hf.dx i).dx i).smul _

theorem heat_integral (ht : Tails μ) (F : Space d) (hf : Poly n f) :
    (∫ x, heat F f x ∂μ) = ∑ i, F i*(∫ x, D i (D i f) x ∂μ) := by
  unfold heat
  rw [integral_finsetSum _ (fun i _ => (ht.poly ((hf.dx i).dx i)).const_mul (F i))]
  simp_rw [integral_const_mul]

theorem flux_bound [IsProbabilityMeasure μ] (hd : 2 ≤ d) (ht : Tails μ)
    (hb : ∀ i, i ≠ k → ScoreBound μ i (I i)) (hp : 0 < p k)
    (hf : Poly n f) (c v : ℝ) :
    -8*(1/order d)*v*(∫ x, Delta.rotDiv k f x ∂μ) ≤
      (2/order d)*(∫ x, boxes k p c f x ∂μ) +
      2*(∫ x, heat (flux k p v) f x ∂μ) + fee k p c v I := by
  rw [heat_integral ht _ hf,erase_flux,fee]
  have hq := order_pos hd
  have he := mul_le_mul_of_nonneg_left (axial_integral_sum ht hb hp hf c v)
    (by positivity : 0 ≤ 2/order d)
  rw [show -8*(1/order d)*v = 2/order d*(-4*v) by ring, mul_assoc]
  rw [mul_add, mul_add] at he
  exact he

theorem fee_mono {J : Space d} (hd : 2 ≤ d) (hp : 0 ≤ p k)
    (hi : ∀ i, i ≠ k → I i ≤ J i) (c v : ℝ) : fee k p c v I ≤ fee k p c v J := by
  have hq := order_pos hd
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i h => ?_)) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hi i (Finset.mem_erase.mp h).1)
      (by positivity))) hp

#print axioms flux_bound

end SplitHeat
end Dual
end
end Landau.Sharp
