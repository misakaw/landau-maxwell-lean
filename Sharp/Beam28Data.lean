module
public import Sharp.Mask28Rank
public import Sharp.Beam28Base
public import Sharp.Beam28Map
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

open Two
variable {k : Fin d}

theorem order_eq (d : ℕ) : (d:ℝ) = order d+1 := by unfold order;ring

theorem rel_eq (hd : 2 ≤ d) : relaxationRate d = 4*Axial.n (order d) := by
  have hq := order_pos hd
  rw [relaxationRate,order_eq]
  unfold Axial.n
  field_simp

theorem unit_eq (t : ℝ) : Axial.u (Axial.timeX t) = Real.exp (-2*t) := by
  unfold Axial.u Axial.r Axial.timeX
  rw [sub_sub_cancel,sq,← Real.exp_add]
  congr 1
  ring

theorem AxialData.temps (h : AxialData μ k) (hs : Standard μ) (t : ℝ) :
    clockTemp μ t = axis k (1+order d*thermalFactor d t) (1-thermalFactor d t) :=
  funext (h.temp hs t)

theorem AxialData.matrix_eq (h : AxialData μ k) (hd : 2 ≤ d) (hs : Standard μ) (t : ℝ) :
    prescribed μ t = axis k (1-thermalFactor d t) (1+thermalFactor d t/order d) :=
  funext (h.matrix hd hs t)

theorem AxialData.means (h : AxialData μ k) (hs : Standard μ) (t : ℝ) :
    meanSq μ t = axis k (massB (order d) (Axial.timeX t)) 0 := by
  funext i
  rw [meanSq,axis,massB,unit_eq,← order_eq]
  split
  · next h' => subst i; rw [show Velocity.diagonal μ k = (d:ℝ) from h,mul_comm]
  next h' => rw [h.cold hs h',mul_zero]

theorem AxialData.var (h : AxialData μ k) (hs : Standard μ) (t : ℝ) :
    clockVar μ t =
    axis k (Axial.cap (order d) (thermalFactor d t) (Axial.timeX t)) (1-thermalFactor d t) := by
  funext i
  change clockTemp μ t i - meanSq μ t i = _
  rw [h.temps hs,h.means hs]
  unfold axis
  split
  · rfl
  exact sub_zero _

theorem AxialData.half (h : AxialData μ k) (hd : 2 ≤ d) (hs : Standard μ) (t : ℝ) :
    clockVarHalf μ t = axis k
      (2*massB (order d) (Axial.timeX t) - order d * speed (order d) (thermalFactor d t))
      (speed (order d) (thermalFactor d t)) := by
  funext i
  rw [clockVarHalf,mul_assoc (2:ℝ) (Real.exp (-2*t)^2)]
  change relaxationRate d * (1-clockTemp μ t i)/2 + 2*meanSq μ t i = _
  rw [h.temps hs,h.means hs,rel_eq hd]
  unfold axis speed
  split <;> ring

theorem AxialData.alpha (h : AxialData μ k) (hd : 2 ≤ d) (hs : Standard μ) (t : ℝ) :
    coef μ t (Axial.timeX t) =
      axis k (Axial.A (order d) (thermalFactor d t) (Axial.timeX t))
        (Axial.D (order d) (thermalFactor d t) (Axial.timeX t)) := by
  funext i
  rw [coef,h.half hd hs,h.var hs]
  unfold axis Axial.A Axial.D
  rw [an_eq (order_pos hd),dn_eq]
  split <;> rfl

#print axioms AxialData.alpha

end Dual

end
end Landau.Sharp
