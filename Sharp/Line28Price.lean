module
public import Sharp.Line28Base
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

namespace Line
open Delta Two
variable {k i j : Fin d} {x c v A Y Z B T : ℝ}

def U (d : ℕ) (t : ℝ) :=
  Axial.U (order d) (thermalFactor d t) (retained d t) (Axial.timeX t)

def V (d : ℕ) (t : ℝ) :=
  Axial.V (order d) (thermalFactor d t) (retained d t) (Axial.timeX t)

def credit (d : ℕ) (t x : ℝ) :=
  (order d+2)*x*Axial.u (Axial.timeX t)/Axial.s (Axial.timeX t) -
    top d t x 0 - order d*low d t x 0

def rate (w h P I : ℝ) := (P/w+(w-2*h)*I)/2

theorem price (hd : 2 ≤ d) (hs : Standard μ) (hk : AxialData μ k)
    (t x h P Q w z : ℝ) :
    Delta.price μ k t x h 0 (axis k (1/w) (1/z)) (axis k P Q) 0
      (chordInfo μ 0 ((d:ℝ)/order d) t) =
        2*(top d t x 0 + rate w h P (U d t)) +
        order d*(2*(low d t x 0 + rate z h Q (V d t))) := by
  have he (i : Fin d) :
      chordInfo μ 0 ((d:ℝ)/order d) t i - 1/clockVar μ t i =
        axis k (U d t) (V d t) i := congrFun (hk.excess hd hs t) i
  have hr (i : Fin d) :
      2*axis k (top d t x 0) (low d t x 0) i + axis k (1/w) (1/z) i * axis k P Q i +
        (1/axis k (1/w) (1/z) i - 2*h)*axis k (U d t) (V d t) i =
        axis k (2*(top d t x 0+rate w h P (U d t)))
          (2*(low d t x 0+rate z h Q (V d t))) i := by
    unfold axis rate
    split <;> simp only [one_div,inv_inv] <;> ring
  simp only [Delta.price,project hd hs hk,Pi.zero_apply,zero_div,add_zero,he,hr,axis_sum]

variable {w z : ℝ}

theorem positive (hw : 0 < w) (hz : 0 < z) (k i : Fin d) :
    0 < axis k (1/w) (1/z) i := by
  unfold axis
  split <;> positivity

theorem admissible (hw : 2*h ≤ w) (hz : 2*h ≤ z) (k i : Fin d) :
    0 ≤ 1/axis k (1/w) (1/z) i - 2*h + (0 : Space d) i := by
  simp only [Pi.zero_apply,add_zero,sub_nonneg,axis]
  split
  · simpa only [one_div,inv_inv] using hw
  simpa only [one_div,inv_inv] using hz

#print axioms price
#print axioms admissible

end Line

end Dual

end
end Landau.Sharp
