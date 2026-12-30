module
public import Sharp.Calm29Geometric
public import Sharp.Crate29Axis
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Calm
variable {d : ℕ}

open Rill (β Y W R)
open Arch (cutoff)
open Dual.SplitHeat.BeamModel (beta)
open Crate (radius axis)
variable {t u S r j : ℝ}

open Crate (Curve Quota)

private theorem val_nil (x : ℝ) : Crate.value x [] = 0 := rfl
private theorem val_cons (x : ℝ) (v : ℤ) (w : List ℤ) :
    Crate.value x (v::w) = (v:ℝ)+x*Crate.value x w := rfl

theorem tableS (j t : ℝ) :
    (axis .S).val (6*j-1) (t/radius) = t := by
  simp only [axis,Curve.val,Curve.unit,val_nil,val_cons]
  norm_num [Quota.val,Quota.frac,radius]
  ring

theorem tableB (j t : ℝ) :
    (axis .B).val (6*j-1) (t/radius) = seriesB (1-j) t := by
  simp only [axis,Curve.val,Curve.unit,val_nil,val_cons]
  norm_num [Quota.val,Quota.frac,radius,seriesB]
  ring

theorem tableL (j t : ℝ) :
    (axis .L).val (6*j-1) (t/radius) = seriesL (1-j) t := by
  simp only [axis,Curve.val,Curve.unit,val_nil,val_cons]
  norm_num [Quota.val,Quota.frac,radius,seriesL]
  ring

theorem tableB₁ (j t : ℝ) :
    (axis .B₁).val (6*j-1) (t/radius) = (1-j)*seriesD (1-j) t := by
  simp only [axis,Curve.val,Curve.unit,val_nil,val_cons]
  norm_num [Quota.val,Quota.frac,radius,seriesD]
  ring

theorem tableL₁ (j t : ℝ) :
    (axis .L₁).val (6*j-1) (t/radius) = seriesD (1-j) t := by
  simp only [axis,Curve.val,Curve.unit,val_nil,val_cons]
  norm_num [Quota.val,Quota.frac,radius,seriesD]
  ring

#print axioms tableB₁

end Calm
end
end Landau.Sharp
