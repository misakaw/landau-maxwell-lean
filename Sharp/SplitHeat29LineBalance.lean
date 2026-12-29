module
public import Sharp.SplitHeat29LineTotal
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

theorem M_eq (hd : 2 ≤ d) (t : ℝ) :
    M d t = (1-1/order d)*E d t + (1/order d)*(Line.cap d t+Line.base d t) := by
  have hq := order_pos hd
  unfold M E Line.cap Axial.cap Line.base massB
  field_simp
  ring

theorem H_eq (hd : 2 ≤ d) (t : ℝ) :
    H d t = 2*(E d t-Line.cap d t) := by
  have hq := order_pos hd
  unfold H g speed Axial.n E Line.cap Axial.cap Line.base massB
  field_simp
  ring

theorem g_eq (d : ℕ) (t : ℝ) : g d t = 2*(M d t-E d t) := by
  unfold g speed Axial.n E M
  ring

theorem rate_eq (hd : 2 ≤ d) (t : ℝ) : -2*g d t/order d =
    2*(1/order d)*(H d t-2*Line.base d t)+2*(1-1/order d)*g d t := by
  have hq := order_pos hd
  unfold H
  field_simp
  ring

def baseRate (d : ℕ) (t x c r l a b da db : ℝ) :=
  floorRate (1/order d) (E d t) (Line.cap d t) (Line.base d t) r (order d*l) c x
    (Line.top d t x a) (Line.low d t x b) (H d t) (g d t)
    (2*g d t) (-2*g d t/order d) da db

def net (d : ℕ) (t x c r l a b da db : ℝ) :=
  r*hot (E d t) c (Line.top d t x a) (Line.low d t x b) (U d t x c da b) a b (infoCold d t) +
    order d*l*cold (1/order d) (Line.cap d t) (Line.base d t) (M d t) c x
      (Line.top d t x a) (Line.low d t x b) (V d t x c r l a b db)

theorem projected (hd : 2 ≤ d) (ht : 0 < t) (hv : 0 < Line.cap d t)
    {x l : ℝ} (hx : 0 < x) (hl : 0 < l) (c r a b da db : ℝ) :
    gross d t x c r l a b da db - baseRate d t x c r l a b da db =
      net d t x c r l a b da db := by
  have hq := order_pos hd
  unfold gross baseRate net
  refine project _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (M_eq hd t)
    (H_eq hd t) (g_eq d t) rfl (rate_eq hd t) (top_eq hv x a) (low_eq ht d hd x b) ?_ ?_
  · rw [U_eq hd ht,axialN]
    field_simp
    ring
  rw [show 2*(order d*l)*M d t * V d t x c r l a b db =
      order d*l*(2*M d t * V d t x c r l a b db) by ring,
    V_eq hd,sideN]
  field_simp
  ring

#print axioms projected

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
