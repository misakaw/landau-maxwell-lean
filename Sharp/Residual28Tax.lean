module
public import Sharp.Residual28Path
public import Sharp.Drift28Pool
public import Sharp.Drift28Clock
public import Sharp.Weight28Invoice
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

namespace Delta

def tax (μ : Measure (Space d)) (k : Fin d) (t x c h v κ : ℝ) (i : Fin d) :=
  (demand μ t x c h v i)^2/(2*prescribed μ t i) +
  (1/order d)*c^2/2 * (∑ j, (star k j i)^2 * clockTemp μ t j) +
  2*c*((1/order d)*(∑ j, star k j i * load μ k t x h κ j) -
    drift (star k) i * load μ k t x h κ i)

theorem cost_shift (k : Fin d) (p J : Space d) (c h κ : ℝ) :
    2*h*(∑ i, force (star k) p c i) + 2*κ*(∑ i, force (star k) p c i * J i) =
      ∑ i, p i * (2*c*((1/order d)*(∑ j, star k j i * (h + κ*J j)) -
        drift (star k) i * (h + κ*J i))) := by
  have he : 2*h*(∑ i, force (star k) p c i) + 2*κ*(∑ i, force (star k) p c i * J i) =
      2*∑ i, force (star k) p c i * (h+κ*J i) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  let y := fun i => h + κ*J i
  change 2*(∑ i, force (star k) p c i * y i) =
    ∑ i, p i * (2*c*((1/order d)*(∑ j, star k j i*y j) - drift (star k) i*y i))
  unfold force row
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem tax_split (hd : 2 ≤ d) (hs : Standard μ) (k : Fin d)
    (t x c h v κ : ℝ) (hx : 0 < x) (i : Fin d) :
    levy (star k) (prescribed μ t) (offset (driftRate (prescribed μ t) (order d)) x (v+2*h))
      (clockTemp μ t) c x i +
    (2*c*((1/order d)*(∑ j, star k j i * (h + κ*Ray.Jpool μ k t j)) -
      drift (star k) i * (h + κ*Ray.Jpool μ k t i))) =
      tax μ k t x c h v κ i := by
  have he : (∑ j, star k j i * load μ k t x h κ j) =
      x*(∑ j, star k j i * changeRate (prescribed μ t) (clockTemp μ t) j) +
      ∑ j, star k j i * (h + κ*Ray.Jpool μ k t j) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [load,tempHalf,change_rate hd hs]
    ring
  rw [levy,tax,he,demand,offset,mul_add x (driftRate _ _ _),mul_div_cancel₀ _ hx.ne',
    change_rate hd hs,load,tempHalf]
  ring

theorem due_eq (hd : 2 ≤ d) (hs : Standard μ) (k : Fin d)
    (R : Clock) (G : Gauge) (p : Space d) (T : ℝ) (hx : 0 < R.u t) :
    G.due (R.scheme μ k p T) μ k p T t =
      (∑ i, evolve p T t i * tax μ k t (R.u t) (R.c t) (G.H t) (G.D t) G.κ i) +
      Turn.extra k (Turn.provision μ p T (Velocity.diagonal μ)) (R.c t) t := by
  unfold Gauge.due Gauge.cost Scheme.q
  rw [bill_levy,add_right_comm _ (Turn.extra _ _ _ _),add_assoc _ (2*G.H t * _)]
  congr 1
  simp only [Clock.scheme,track,Gauge.N]
  rw [cost_shift,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add,tax_split hd hs k _ _ _ _ _ _ hx]

#print axioms due_eq

end Delta

end Dual

end
end Landau.Sharp
