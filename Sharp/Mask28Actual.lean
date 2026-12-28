module
public import Sharp.Mask28Match
public import Sharp.Mask28Rank
public import Sharp.Weight28Ready
public import Sharp.Transverse28Cancel
public import Sharp.PhysicalProfile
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

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

open Landau.Velocity.Walk

variable [NeZero d] {ι : Type*} [Fintype ι] {A : Cloud ι d} {k : Fin d}

theorem AxialData.match (hd : 2 ≤ d) (h : AxialData A.start k)
    (hs : Standard A.start) (hr : Rich A.start) (a : ι) (ht : 0 < t) :
    Matches (star k) (prescribed A.start t) (tagFlow A a t) := by
  have hy : LinearLaw (prescribed A.start) (tagFlow A a) :=
    CommonLinear.prescribed_law hd hs (dirac_second (A.z a)) zero_lt_one
  have hz : tagFlow A a 0 = Measure.dirac (A.z a k • e k) :=
    (System.curve_zero _ _).trans (congrArg Measure.dirac (h.start hs a))
  have hi := hr.tail (A.z a) _ ht
  apply match_star hd _ _ hi.poly
  intro i j hij hi' hj' n f hf
  exact rot_cutoff_zero (invariant_cold_rotation_first hy k i j hij hi' hj'
    (fun s => 1-thermalFactor d s) (fun s => 1+thermalFactor d s/order d) (h.matrix hd hs)
    _ hz (fun i => (prescribed_cont _ i).continuousOn)
    (fun _ hs' => hs.prescribed_allowed hd hs') t ht.le)
    hf.smooth (hi.poly (hf.spin i j))

theorem AxialData.admissible (hv : MomentFlow ν) (he : ν 0 = A.start) (ht : 0 < t)
    (h : AxialData A.start k) (hr : Rich A.start) {P : Space d}
    (hc : Charges A.start (star k) t P) :
    Admissible ν A.start t (Axial.timeX t) P
      (chordInfo A.start 0 ((d:ℝ)/order d) t) := by
  have hs : Standard A.start := he ▸ hv.normal 0 le_rfl
  have hz : MinDiffusion A.start 0 := he ▸ min_zero hv
  exact hr.admissible hv he ht hz (star_diag k)
    (fun a _ hs' => h.match hv.dim hs hr a hs'.1) hc

theorem Rich.full (hv : MomentFlow ν) (he : ν 0 = A.start) (ht : 0 < t)
    (hr : Rich A.start) {P : Space d} {δ : ℝ} (hδ : MinDiffusion A.start δ)
    (hc : Charges A.start off t P) :
    Admissible ν A.start t (Axial.timeX t) P
      (chordInfo A.start δ ((d:ℝ)/order d) t) :=
  hr.admissible hv he ht hδ off_diag
    (fun k s hs => matches_off hv.dim _ (hr.tail (A.z k) s hs.1).poly) hc

#print axioms AxialData.admissible
#print axioms Rich.full

end Dual

end
end Landau.Sharp
