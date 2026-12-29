module
public import Sharp.SplitHeat29LineGap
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

theorem g_zero (d : ℕ) : g d 0 = 2*Axial.n (order d) := by
  simp [g,speed,thermalFactor]

theorem H_zero (hd : 2 ≤ d) : H d 0 = 0 := by simp [identity_H hd]

theorem H_scale (hd : 2 ≤ d) :
    Tendsto (fun t => H d t/t) (𝓝[>] (0:ℝ)) (𝓝 (8*Axial.n (order d))) := by
  apply Chord.first_limit (H_zero hd)
  apply (H' hd 0).congr_deriv
  rw [H_zero hd,g_zero]
  ring

theorem cold_gap (hd : 2 ≤ d) :
    Tendsto (fun t => (t*g d t-E d t/2)/t^2) (𝓝[>] (0:ℝ))
      (𝓝 (-4*(Axial.n (order d))^2)) := by
  let y := fun s => 2*(-2*g d s/order d)-4*g d s
  refine Chord.quadratic_limit (g:=fun t => t*y t) (by simp [E,thermalFactor]) ?_ (by simp) ?_
  swap
  · have hh : HasDerivAt y (2*(-2*y 0/order d)-4*y 0) 0 :=
      ((((g' hd 0).const_mul (-2)).div_const (order d)).const_mul 2).sub
        ((g' hd 0).const_mul 4)
    apply ((hasDerivAt_id' 0).mul hh).congr_deriv
    simp only [y,g_zero]
    unfold Axial.n
    ring
  intro s
  apply (((hasDerivAt_id' s).mul (g' hd s)).sub ((E' hd s).div_const 2)).congr_deriv
  simp only [y]
  ring

#print axioms H_scale
#print axioms cold_gap

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
