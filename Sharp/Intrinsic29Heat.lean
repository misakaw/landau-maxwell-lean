module
public import Sharp.Intrinsic29Normalize
public import Sharp.Intrinsic29Increment
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Intrinsic
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}
open Arch (fraction time cutoff rewind gap clock_pos)
variable {G : ℕ → Grid T} {a : ℕ → ℝ} {h j θ : ℝ}
variable {l : ℝ}
def heatBase (d : ℕ) (l ξ r h : ℝ) :=
  hotPart (beta d) l (ratio d ξ) (instant d ξ r) (lapse d ξ r h)
    (h*pace d ξ r h) (offset d ξ r)

def coldBase (d : ℕ) (l ξ r h : ℝ) :=
  exprel (-2*lapse d ξ r h) + beta d*(1-l*ξ)*
    kick (beta d) (instant d ξ r) (lapse d ξ r h)

def hotHeat (d : ℕ) (l ξ r h : ℝ) :=
  Real.exp (4*instant d ξ (r+h)) * pace d ξ r h * heatBase d l ξ r h / baseVar d l ξ

def coldHeat (d : ℕ) (l ξ r h : ℝ) :=
  Real.exp (2*(1+beta d)*instant d ξ (r+h)) * pace d ξ r h *
    coldBase d l ξ r h / baseVar d l ξ

theorem heatBase_eq (hd : 4 ≤ d) (ha : Valid ξ r h) (l : ℝ) :
    width d ξ*heatBase d l ξ r h =
      exprel (-2*lapse d ξ r h)-(1-l*ξ)*kick (beta d) (instant d ξ r) (lapse d ξ r h) := by
  have hh : width d ξ*(h*pace d ξ r h) = 2*lapse d ξ r h := by
    rw [lapse_eq_pace hd ha]
    ring
  exact hotPart_eq hh (instant_eq hd ξ r).symm (ratio_eq hd ha.width.2) _ _

theorem heatBase_zero (d : ℕ) (l r : ℝ) :
    heatBase d l 0 r 0 = 2*(1+beta d)*r+l := by
  simp [heatBase,hotPart,kick,attenuation]

theorem coldBase_zero (d : ℕ) (l r : ℝ) :
    coldBase d l 0 r 0 = 1+beta d := by
  simp [coldBase,kick,attenuation]

theorem hotHeat_zero (hd : 4 ≤ d) (l r : ℝ) :
    hotHeat d l 0 r 0 = 2*r+l/(1+beta d) := by
  have hp := (Rectangle.small hd).1
  simp only [hotHeat,add_zero,instant_zero,mul_zero,Real.exp_zero,pace_at,speed_zero,
    one_mul,heatBase_zero,baseVar_zero]
  field_simp

theorem coldHeat_zero (hd : 4 ≤ d) (l r : ℝ) :
    coldHeat d l 0 r 0 = 1 := by
  have hp := (Rectangle.small hd).1
  simp only [coldHeat,add_zero,instant_zero,mul_zero,Real.exp_zero,pace_at,speed_zero,
    one_mul,coldBase_zero,baseVar_zero]
  exact div_self (by positivity)

def sourceHot (d : ℕ) (l ξ r : ℝ) :=
  1-(1-l*ξ)*Real.exp (-4*(1+beta d)*instant d ξ r)

def sourceCold (d : ℕ) (l ξ r : ℝ) :=
  1+beta d*(1-l*ξ)*Real.exp (-4*(1+beta d)*instant d ξ r)

theorem heatBase_at (hd : 4 ≤ d) (hξ : ξ ∈ Ioo (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (l : ℝ) :
    heatBase d l ξ r 0 = sourceHot d l ξ r / width d ξ := by
  have hv : Valid ξ r 0 := ⟨⟨hξ.1.le,hξ.2⟩,hr.1,le_rfl,by simpa using hr.2⟩
  rw [eq_div_iff (width_pos hd hξ).ne',mul_comm,heatBase_eq hd hv]
  simp [sourceHot,kick,attenuation]

theorem coldBase_at (d : ℕ) (l ξ r : ℝ) :
    coldBase d l ξ r 0 = sourceCold d l ξ r := by
  simp [coldBase,sourceCold,kick,attenuation]

#print axioms heatBase_eq
#print axioms hotHeat_zero
#print axioms coldHeat_zero

end Intrinsic
end
end Landau.Sharp
