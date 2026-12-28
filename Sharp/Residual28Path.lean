module
public import Sharp.Residual28Base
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

def load (μ : Measure (Space d)) (k : Fin d) (t x h κ : ℝ) (i : Fin d) :=
  x * tempHalf μ t i + h + κ * Ray.Jpool μ k t i

def demand (μ : Measure (Space d)) (t x c h v : ℝ) (i : Fin d) :=
  c*prescribed μ t i + x * driftRate (prescribed μ t) (order d) i + (v+2*h)

def numerator (μ : Measure (Space d)) (k : Fin d) (t x h κ : ℝ) (i : Fin d) :=
  x * clockVarHalf μ t i + h + κ * (Ray.Jpool μ k t i - Ray.side k i * meanSq μ t i)

def slopeNum (μ : Measure (Space d)) (k : Fin d) (t x c h v κ : ℝ) (i : Fin d) :=
  c*(clockVarHalf μ t i - prescribed μ t i) + demand μ t x c h v i -
    4*numerator μ k t x h κ i + 2*(1/order d)*others (load μ k t x h κ) i

theorem load_split (μ : Measure (Space d)) (k : Fin d) (t x h κ : ℝ) (i : Fin d) :
    load μ k t x h κ i = numerator μ k t x h κ i + β k x κ i * meanSq μ t i := by
  unfold load numerator β tempHalf
  ring

theorem load_others (hd : 2 ≤ d) (hs : Standard μ)
    (k : Fin d) (t x h κ : ℝ) (i : Fin d) :
    2*(1/order d)*others (load μ k t x h κ) i =
      x*driftRate (prescribed μ t) (order d) i + 2*h +
        κ*(2*(1/order d)*others (Ray.Jpool μ k t) i) := by
  rw [pres_rate hd hs]
  unfold others load
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have hq := order_pos hd
  field_simp
  unfold order
  ring

theorem numerator_eq (hd : 2 ≤ d) (hs : Standard μ) (k : Fin d) (ht : 0 < t)
    (x h κ : ℝ) (i : Fin d) :
    numerator μ k t x h κ i = α μ k t x h κ i * clockVar μ t i := by
  have hx := clockVar_pos hd hs ht i
  exact (div_mul_cancel₀ (numerator μ k t x h κ i) hx.ne').symm

theorem num_diff (hd : 2 ≤ d) (hs : Standard μ) (k : Fin d) (i : Fin d)
    {X H : ℝ → ℝ} {c v : ℝ} (hx : HasDerivAt X c t) (hh : HasDerivAt H v t)
    (κ : ℝ) :
    HasDerivAt (fun s => numerator μ k s (X s) (H s) κ i)
      (slopeNum μ k t (X t) c (H t) v κ i) t := by
  have hy := (((hx.mul (tempHalf_diff hd hs t i)).add hh).add
    ((Ray.Jpool_hasDerivAt hd μ k i t).const_mul κ))
  have hl : HasDerivAt (fun s => β k (X s) κ i) (-2*c) t :=
    (hx.const_mul (-2)).add_const _
  have he : (fun s => numerator μ k s (X s) (H s) κ i) = fun s =>
      load μ k s (X s) (H s) κ i - β k (X s) κ i * meanSq μ s i := by
    funext s
    rw [load_split,add_sub_cancel_right]
  rw [he]
  apply (hy.sub (hl.mul (Ray.meanSq_hasDerivAt μ i t))).congr_deriv
  rw [slopeNum,load_others hd hs,Ray.responseBeta_eq_inv_order]
  unfold demand numerator tempHalf β
  ring

#print axioms num_diff

end Delta

end Dual

end
end Landau.Sharp
