module
public import Sharp.Beam28Flow
public import Sharp.Reserve28Reduction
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

theorem AxialData.forcing_raw (h : AxialData μ k) (hd : 2 ≤ d) (hs : Standard μ) (t : ℝ) :
    forcing μ (star k) t = axis k
      (hot (order d) (thermalFactor d t) (Axial.timeX t) (Axial.r (Axial.timeX t))
        (massB (order d) (Axial.timeX t)) (Axial.A (order d) (thermalFactor d t) (Axial.timeX t))
        (Axial.D (order d) (thermalFactor d t) (Axial.timeX t)))
      (Two.cold (order d) (thermalFactor d t) (Axial.timeX t) (Axial.r (Axial.timeX t))
        (massB (order d) (Axial.timeX t)) (Axial.A (order d) (thermalFactor d t) (Axial.timeX t))
        (Axial.D (order d) (thermalFactor d t) (Axial.timeX t))) := by
  funext i
  rw [forcing,h.basePair hd hs,axis_loss hd,rateBase,h.alpha hd hs,h.half hd hs,
    h.accel hd hs,h.means hs,tariff,levy,h.driftRate hd hs,h.growth hd hs,
    h.temps hs,h.matrix_eq hd hs,axis_drift hd]
  simp only [star_sq,star_sum]
  unfold axis
  split <;> rfl

theorem AxialData.forcing_eq (h : AxialData μ k) (hd : 2 ≤ d) (hs : Standard μ)
    (ht : 0 < t) : forcing μ (star k) t = axis k
      (Axial.F (order d) (thermalFactor d t) (Axial.timeX t))
      (Axial.G (order d) (thermalFactor d t) (Axial.timeX t)) := by
  have hv := clockVar_pos hd hs ht k
  rw [h.var hs,axis,ite_eq_left rfl] at hv
  have hR : 0 < 1-thermalFactor d t := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (relaxationRate_pos hd)) ht))
  have hq := order_pos hd
  rw [h.forcing_raw hd hs, hot_eq hq hR hv,cold_eq hq hR (add_pos hq (thermalFactor_pos d t)) hv]

#print axioms AxialData.forcing_eq

end Dual

end
end Landau.Sharp
