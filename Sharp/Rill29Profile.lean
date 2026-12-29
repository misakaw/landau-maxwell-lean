module
public import Sharp.Rill29Values
public import Sharp.Sill29Fields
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

def waveDot (d : ℕ) (S r : ℝ) :=
  (β d (r*S)*(R d (r*S)+W d (r*S))*r*S-R d (r*S))/S^2

def profile (d : ℕ) (S r : ℝ) : Sill.Data where
  S := S
  B := β d (r*S)
  B₁ := (1-beta d)*r*(β d (r*S))^2
  L := S*β d (r*S)
  L₁ := (β d (r*S))^2
  H := wave d S r
  H₁ := waveDot d S r

theorem dprofileB (ht : 0 < cutoff d (r*S)) :
    HasDerivAt (fun u => β d (r*u)) (profile d S r).B₁ S := by
  have hh : HasDerivAt (fun u => r*u) r S := by
    simpa only [mul_one] using (hasDerivAt_id' S).const_mul r
  have hb := (dβ ht).comp S hh
  rw [show (profile d S r).B₁ = (1-beta d)*(β d (r*S))^2*r by simp [profile]; ring]
  exact hb

theorem dwave (hd : 4 ≤ d) (hs : 0 < S) (ht : 0 < cutoff d (r*S)) :
    HasDerivAt (fun u => wave d u r) (waveDot d S r) S := by
  have hh : HasDerivAt (fun u => r*u) r S := by
    simpa only [mul_one] using (hasDerivAt_id' S).const_mul r
  have h := ((dR hd ht).comp S hh).div (hasDerivAt_id' S) hs.ne'
  simpa only [wave,waveDot,Function.comp_apply,mul_one,one_mul] using! h

theorem linkL (ht : 0 < cutoff d (r*S)) :
    (profile d S r).L₁ = β d (r*S)+S*(profile d S r).B₁ := by
  have h := cancel ht
  unfold cutoff at h
  simp only [profile]
  linear_combination β d (r*S)*h

#print axioms linkL
#print axioms dwave

end Rill
end
end Landau.Sharp
