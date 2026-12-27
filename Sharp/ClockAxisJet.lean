module
public import Sharp.ClockIntegrand
public import Sharp.ClockAnisotropy
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace ClockJet
open ClockAmp

def axisDamp (d : ℕ) : ClockJet :=
  (c 2).mul ((idAmp.left.add idAmp.right).add (ClockAmp.scale.pair.mul (c (order d)⁻¹)))

def axisForce (hd : 2 ≤ d) (hs : Standard μ) (i : Fin d) : ClockJet :=
  ((c 2).mul ClockAmp.scale.pair).mul
    (((c d).mul (root hd hs i).pair).sub (total fun j => (root hd hs j).pair))

def axisFull (hd : 2 ≤ d) (hs : Standard μ) (i : Fin d) : ClockJet :=
  (((axisDamp d).mul (c (-1))).exp.mul (c ((d:ℝ)*diagonal μ i-d))).add
    ((((axisDamp d).mul (zeroParam (fun x => x-1) (by fun_prop))).exp).mul
      (axisForce hd hs i))

theorem axisDamp_v (d : ℕ) (a b x : ℝ) :
    (axisDamp d).v a b x = clockAxisRate d a b := by
  rw [clockAxisRate,div_eq_mul_inv]
  rfl

theorem axisForce_v (hd : 2 ≤ d) (hs : Standard μ) (i : Fin d) (a b x : ℝ) :
    (axisForce hd hs i).v a b x = clockAxisSource μ i a b x := rfl

theorem axisFull_v (hd : 2 ≤ d) (hs : Standard μ) (i : Fin d) (a b x : ℝ) :
    (axisFull hd hs i).v a b x =
      Real.exp (-clockAxisRate d a b)*((d:ℝ)*diagonal μ i-d) +
        Real.exp (clockAxisRate d a b*(x-1))*clockAxisSource μ i a b x := by
  simp only [axisFull,add,mul,exp,zeroParam,c,axisDamp_v,axisForce_v,mul_neg_one]

end ClockJet

end
end Landau.Sharp
