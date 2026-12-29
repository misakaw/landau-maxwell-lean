module
public import Sharp.Rill29Path
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Rill
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open BeamModel (beta)
open Vista (clock damp cap)
open Arch (rewind cutoff time)
open Intrinsic (width instant speed distance baseVar entries variation)
variable {ξ r S l : ℝ}
/-- The two scalar blocks before restoring the trace and the
symmetric deficit. The endpoint hot and cold amplitudes are held fixed
when the path parameter r varies. -/
def A (l ξ : ℝ) := 1-l*ξ
def hot (d : ℕ) (l ξ r : ℝ) :=
  let S := Intrinsic.width d ξ
  (G d (r*S)-A l ξ*R d (r*S))/(baseVar d l ξ*S^2)

def cold (d : ℕ) (l ξ r : ℝ) :=
  let S := Intrinsic.width d ξ
  cutoff d (r*S)*(G d (r*S)+beta d*A l ξ*R d (r*S))/(baseVar d l ξ*S)

def N (d : ℕ) (l ξ : ℝ) := (1+beta d)*A l ξ/baseVar d l ξ
def wave (d : ℕ) (S r : ℝ) := R d (r*S)/S

def riseHot (d : ℕ) (l ξ r : ℝ) :=
  let S := Intrinsic.width d ξ
  β d (r*S)*((Y d (r*S))^2-A l ξ*W d (r*S))/(baseVar d l ξ*S)

def riseCold (d : ℕ) (l ξ r : ℝ) :=
  let S := Intrinsic.width d ξ
  ((Y d (r*S))^2+beta d*A l ξ*W d (r*S))/baseVar d l ξ

theorem zero_hot (d : ℕ) (l ξ : ℝ) : hot d l ξ 0 = 0 := by
  simp [hot,G,R,Y,W,rewind,cutoff]

theorem zero_cold (d : ℕ) (l ξ : ℝ) : cold d l ξ 0 = 0 := by
  simp [cold,G,R,Y,W,rewind,cutoff]

theorem relation (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1) (hξ : ξ ∈ Ioo (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) :
    N d l ξ*wave d (Intrinsic.width d ξ) r =
      speed d ξ r*cold d l ξ r-Intrinsic.width d ξ*hot d l ξ r := by
  have hv := Intrinsic.baseVar_pos hd hl (Ioo_subset_Ico_self hξ)
  have hs := Intrinsic.width_pos hd hξ
  have hc : 0 < cutoff d (r*Intrinsic.width d ξ) := valid hd hξ hr
  simp only [N,wave,cold,hot,speed_eq,β]
  field_simp
  ring

#print axioms relation

end Rill
end
end Landau.Sharp
