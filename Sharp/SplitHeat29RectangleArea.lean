module
public import Sharp.SplitHeat29RectangleState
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

namespace Rectangle
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.Axial
variable {T x y z j u U w P B K D M R₀ : ℝ}

def area (x y j : ℝ) :=
  (85*x^2/2-30*x^3+23*x^4/2-4*x+
    j*(4*x-25*x^2+50*x^3-15*x^4)+26*y*x^5)/20

theorem area_deriv (x y j : ℝ) :
    HasDerivAt (fun z => area z y j) (rate x y j) x := by
  have h := hasDerivAt_id' x
  have hf := (((((h.pow 2).const_mul 85).div_const 2).sub
    ((h.pow 3).const_mul 30)).add (((h.pow 4).const_mul 23).div_const 2)).sub
      (h.const_mul 4)
  have hg := (((h.const_mul 4).sub ((h.pow 2).const_mul 25)).add
    ((h.pow 3).const_mul 50)).sub ((h.pow 4).const_mul 15)
  apply (((hf.add (hg.const_mul j)).add
    ((h.pow 5).const_mul (26*y))).div_const 20).congr_deriv
  unfold Digits.Vector.Axial.rate
  norm_num
  ring

def allowance (d : ℕ) (T t : ℝ) :=
  order d*scale t/(2-scale t)+scale T*area (scale t/scale T) (scale T) (beta d)

theorem total_deriv (d : ℕ) (hT : 0 < T) (t : ℝ) :
    HasDerivAt (allowance d T)
      (2*(1-scale t)*(2*order d/(2-scale t)^2+
        rate (scale t/scale T) (scale T) (beta d))) t := by
  have hu := positive hT
  have hh : 0 < 2-scale t := by linarith only [remaining t]
  have h := Chord.scale_ode t
  have he := ((area_deriv (scale t/scale T) (scale T) (beta d)).comp t
    (h.div_const (scale T))).const_mul (scale T)
  apply (((h.const_mul (order d)).div (h.const_sub 2) hh.ne').add he).congr_deriv
  field_simp
  ring

theorem origin (d : ℕ) (T : ℝ) : allowance d T 0 = 0 := by
  simp [allowance,scale,area]

theorem end_allowance {p : Box} (v : State d T T p) :
    allowance d T T = p.rest := by
  rw [allowance,div_self (positive v.time.1).ne',v.current,v.rank,v.q]
  unfold Box.rest Box.P area
  ring

theorem state_deriv {p : Box} (v : State d T t p) :
    HasDerivAt (allowance d T) p.pay t := by
  have hy := v.good.y.1
  have hf : scale t/scale T = p.x := by rw [v.current,v.last,Box.s,mul_div_cancel_right₀ _ hy.ne']
  have h := total_deriv d (v.time.1.trans_le v.time.2) t
  rw [hf,v.current,v.last,v.rank,v.q] at h
  exact h

#print axioms end_allowance
#print axioms state_deriv

end Rectangle

end SplitHeat
end Dual
end
end Landau.Sharp
