module
public import Sharp.SplitHeat29LineSpeeds
public import Sharp.SplitHeat29LineWeights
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

def baseValue (d : ℕ) (t x r l a b : ℝ) :=
  r*((Line.top d t x a)^2*Line.cap d t+4*x^2*Line.base d t)+
  order d*l*((Line.low d t x b)^2*E d t)

theorem baseValue' (hd : 2 ≤ d) (k : Fin d) (ht : 0 < t) (hv : 0 < Line.cap d t)
    {X A B : ℝ → ℝ} {c da db : ℝ} (hx : HasDerivAt X c t)
    (ha : HasDerivAt A da t) (hb : HasDerivAt B db t) (w z T : ℝ) :
    HasDerivAt (fun s =>
      baseValue d s (X s) (R d w z T s) (L d w z T s) (A s) (B s))
      (baseRate d t (X t) c (R d w z T t) (L d w z T t) (A t) (B t) da db) t := by
  have h₁ := quotient_square ((hx.mul (H' hd t)).add ha) (cap' hd t) hv
  have h₂ := quotient_square ((hx.mul (g' hd t)).add hb) (E' hd t) (Line.gap_pos hd ht)
  have h₃ := ((hx.pow 2).const_mul 4).mul (base' d t)
  apply (((R' hd k w z T t).mul (h₁.add h₃)).add
    (((L' hd w z T t).const_mul (order d)).mul h₂)).congr_deriv
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
  rw [baseRate,floorRate]
  simp only [show (X t*H d t+A t)/Line.cap d t = Line.top d t (X t) (A t) from rfl,
    show (X t*g d t+B t)/E d t = Line.low d t (X t) (B t) from rfl]
  have hq := order_pos hd
  field_simp
  ring

#print axioms baseValue'

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
