module
public import Sharp.SplitHeat29LineRaw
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

def U (d : ℕ) (t x c v b : ℝ) :=
  (c*E d t+x*axialN d t x v b)/(2*E d t)

def V (d : ℕ) (t x c r l a b v : ℝ) :=
  (c*M d t+x*sideN d t x r l a b v)/(2*M d t)

theorem M_pos (hd : 2 ≤ d) (t : ℝ) : 0 < M d t :=
  add_pos zero_lt_one (div_pos (thermalFactor_pos d t) (order_pos hd))

theorem top_eq (hv : 0 < Line.cap d t) (x a : ℝ) :
    a = Line.top d t x a * Line.cap d t - x*H d t := by
  change a = (x*H d t+a)/Line.cap d t * Line.cap d t - _
  rw [div_mul_cancel₀ _ hv.ne',add_sub_cancel_left]

theorem low_eq (ht : 0 < t) (d : ℕ) (hd : 2 ≤ d) (x b : ℝ) :
    b = Line.low d t x b * E d t - x*g d t := by
  change b = (x*g d t+b)/E d t * E d t - _
  have he : 0 < E d t := Line.gap_pos hd ht
  rw [div_mul_cancel₀ _ he.ne',add_sub_cancel_left]

theorem U_eq (hd : 2 ≤ d) (ht : 0 < t) (x c v b : ℝ) :
    2*E d t * U d t x c v b = c*E d t+x*axialN d t x v b := by
  have he : 0 < E d t := Line.gap_pos hd ht
  exact mul_div_cancel₀ _ (by positivity)

theorem V_eq (hd : 2 ≤ d) (t x c r l a b v : ℝ) :
    2*M d t * V d t x c r l a b v = c*M d t+x*sideN d t x r l a b v := by
  have he := M_pos hd t
  exact mul_div_cancel₀ _ (by positivity)

def gross (d : ℕ) (t x c r l a b da db : ℝ) :=
  raw (1/order d) (E d t) (Line.cap d t) (Line.base d t) (M d t) r (order d*l) c x
    (Line.top d t x a) (Line.low d t x b) (U d t x c da b) (V d t x c r l a b db)
    a b (infoCold d t)

theorem cap_pos (hd : 2 ≤ d) (hs : Standard μ) (hk : AxialData μ k) (ht : 0 < t) :
    0 < Line.cap d t := by
  have hh := clockVar_pos hd hs ht k
  rw [hk.var hs,axis,ite_eq_left rfl] at hh
  exact hh

#print axioms cap_pos
#print axioms U_eq
#print axioms V_eq

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
