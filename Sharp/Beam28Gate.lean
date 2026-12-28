module
public import Sharp.Beam28Three
public import Sharp.FastLate28D3Actual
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

namespace Three

def gate : ℝ := -Real.log (37/50)

theorem gate_pos : 0 < gate := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))

theorem gate_time : Axial.timeX gate = 13/50 := by
  rw [Axial.timeX,gate,neg_neg,Real.exp_log (by norm_num)]
  norm_num

theorem gate_scale : scale gate = 1131/2500 := by
  rw [scale_eq,gate_time]
  norm_num [Axial.s,Axial.u,Axial.r]

theorem from_early {ν : Curve 3} (hv : MomentFlow ν)
    (hh : ∀ a, 0 < a → Axial.timeX a ≤ 13/50 → ScaledD ν a ≤ 4) (ht : 0 < t) :
    ScaledD ν t ≤ 4 := by
  rcases le_total t gate with hs|hs
  · exact hh t ht ((Axial.timeX_mono hs).trans gate_time.le)
  exact FastLateD3.actual_continue hv gate_pos hs gate_scale.ge
    (hh gate gate_pos gate_time.le)

theorem finite_all {ι : Type*} [Fintype ι] {A : Cloud ι 3} {k : Fin 3} {ν : Curve 3}
    (hv : MomentFlow ν) (he : ν 0 = A.start) (h : AxialData A.start k) (hr : Rich A.start)
    (ht : 0 < t) : ScaledD ν t ≤ 4 :=
  from_early hv (fun _ ha hb => earlier hv he h hr ha hb) ht

#print axioms finite_all

end Three

end Dual

end
end Landau.Sharp
