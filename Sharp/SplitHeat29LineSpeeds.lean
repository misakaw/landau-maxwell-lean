module
public import Sharp.SplitHeat29LineBalance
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

namespace SplitHeat

namespace BeamModel
open Turn Two Landau.Velocity.Walk
variable {i j k : Fin d} {T : ℝ} {G : Profile} {p : Space d}

theorem thermal' (hd : 2 ≤ d) (t : ℝ) :
    HasDerivAt (thermalFactor d) (-2*g d t) t := by
  refine (((hasDerivAt_id' t).const_mul (-relaxationRate d)).exp).congr_deriv ?_
  unfold g speed thermalFactor
  rw [rel_eq hd]
  ring

theorem base' (d : ℕ) (t : ℝ) :
    HasDerivAt (Line.base d) (-4*Line.base d t) t := by
  have he : Line.base d = fun s => (order d + 1)*Real.exp (-2*s)^2 :=
    funext fun s => by rw [Line.base,massB,unit_eq]
  rw [he]
  apply ((((hasDerivAt_id' t).const_mul (-2:ℝ)).exp.pow 2).const_mul (order d+1)).congr_deriv
  ring

theorem E' (hd : 2 ≤ d) (t : ℝ) : HasDerivAt (E d) (2*g d t) t := by
  exact ((thermal' hd t).const_sub 1).congr_deriv (by ring)

theorem cap' (hd : 2 ≤ d) (t : ℝ) : HasDerivAt (Line.cap d) (2*H d t) t := by
  apply ((((thermal' hd t).const_mul (order d)).const_add 1).sub (base' d t)).congr_deriv
  unfold H
  ring

theorem g' (hd : 2 ≤ d) (t : ℝ) :
    HasDerivAt (g d) (2*(-2*g d t/order d)-4*g d t) t := by
  apply ((thermal' hd t).const_mul (2*Axial.n (order d))).congr_deriv
  unfold Axial.n
  ring

theorem H' (hd : 2 ≤ d) (t : ℝ) :
    HasDerivAt (H d) (2*(2*g d t)-4*H d t) t := by
  have hq := order_pos hd
  apply (((base' d t).const_mul 2).sub ((g' hd t).const_mul (order d))).congr_deriv
  unfold H
  field_simp
  ring

theorem quotient_square {x y : ℝ → ℝ} {v w : ℝ}
    (hx : HasDerivAt x v t) (hy : HasDerivAt y w t) (hp : 0 < y t) :
    HasDerivAt (fun s => (x s/y s)^2*y s) (2*(x t/y t)*v-w*(x t/y t)^2) t := by
  apply (((hx.div hy hp.ne').pow 2).mul hy).congr_deriv
  simp only [Pi.div_apply,Pi.pow_apply]
  ring_nf
  field_simp [hp.ne']
  ring

#print axioms H'
#print axioms cap'
#print axioms quotient_square

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
