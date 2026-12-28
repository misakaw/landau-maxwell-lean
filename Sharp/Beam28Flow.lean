module
public import Sharp.Beam28Data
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

theorem AxialData.driftRate (h : AxialData μ k) (hd : 2 ≤ d) (hs : Standard μ) (t : ℝ) :
    Velocity.driftRate (prescribed μ t) (order d) = axis k
      (2*speed (order d) (thermalFactor d t)) (-2*speed (order d) (thermalFactor d t)/order d) := by
  have hq := order_pos hd
  funext i
  rw [Velocity.driftRate,h.matrix_eq hd hs,order_eq d]
  unfold axis speed Axial.n
  split <;> field_simp <;> ring

theorem AxialData.growth (h : AxialData μ k) (hd : 2 ≤ d) (hs : Standard μ) (t : ℝ) :
    changeRate (prescribed μ t) (clockTemp μ t) = axis k
      (-(order d*speed (order d) (thermalFactor d t))) (speed (order d) (thermalFactor d t)) := by
  funext i
  rw [change_rate hd hs,h.half hd hs,h.means hs]
  unfold axis
  split <;> ring

theorem AxialData.accel (h : AxialData μ k) (hd : 2 ≤ d) (hs : Standard μ) (t : ℝ) :
    changeHalf μ t =
      axis k (4*Axial.n (order d)*(order d*speed (order d) (thermalFactor d t)) -
        8*massB (order d) (Axial.timeX t)) (-4*Axial.n (order d)*speed (order d) (thermalFactor d t)) := by
  funext i
  rw [changeHalf,← change_rate hd hs,h.growth hd hs,h.means hs,rel_eq hd]
  unfold axis
  split <;> ring

theorem AxialData.basePair (h : AxialData μ k) (hd : 2 ≤ d) (hs : Standard μ) (t : ℝ) :
    base μ t = axis k
      (block (Axial.cap (order d) (thermalFactor d t) (Axial.timeX t))
        (massB (order d) (Axial.timeX t)) (Axial.timeX t)
        (Axial.A (order d) (thermalFactor d t) (Axial.timeX t)))
      (block (1-thermalFactor d t) 0 (Axial.timeX t)
        (Axial.D (order d) (thermalFactor d t) (Axial.timeX t))) := by
  funext i
  rw [base,floorCost,h.var hs,h.alpha hd hs,h.means hs]
  unfold axis
  split <;> rfl

#print axioms AxialData.growth
#print axioms AxialData.basePair

end Dual

end
end Landau.Sharp
