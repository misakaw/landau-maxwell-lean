module
public import Sharp.Drift28Heat
public import Sharp.Drift28Pull
public import Sharp.ShiftVelocity28Cloud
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

namespace Ray

variable [NeZero d] {ι : Type*} [Fintype ι] {B : Cloud ι d}

theorem terminal_log (E : Experiment d) (hd : 2 ≤ d) (hs : Standard B.start)
    (ht : 0 < t) (ht' : t ≤ 1/2) (k : Fin d) (j : ι) :
    terminal E B.start (B.z j) (Shift.off k (B.z j)) t (tagLogKernel B 0 t j) =
      deriv (Shift.dilation B.start k t (B.z j)) 1 := by
  have hh := Shift.dilation_score E hd hs ht ht' (B.z j) k 1 zero_le_one
  have he : (B.z j) k • e k + (1:ℝ) • Shift.off k (B.z j) = B.z j := by simp [Shift.off]
  have hm : Shift.clockRay E B.start t ((B.z j) k • e k) (Shift.off k (B.z j)) 1 =
      Shift.clockRay E B.start t (B.z j) (Shift.off k (B.z j)) 0 := by
    funext p
    rw [Shift.clockRay,Shift.clockRay,he,zero_smul,add_zero]
  rw [he,hm] at hh
  exact hh.symm

theorem cloud_log (E : Experiment d) (hd : 2 ≤ d) (hs : Standard B.start)
    (ht : 0 < t) (ht' : t ≤ 1/2) (k : Fin d) :
    (∑ j, B.p j * terminal E B.start (B.z j) (Shift.off k (B.z j)) t (tagLogKernel B 0 t j)) =
      deriv (Shift.cloudEnergy B k t) 1 := by
  have hh := HasDerivAt.fun_sum (u:=Finset.univ) fun j _ =>
    ((Shift.dilation_diff hd hs ht ht' k (B.z j) zero_le_one).hasDerivAt).const_mul (B.p j)
  simp_rw [terminal_log E hd hs ht ht']
  exact hh.deriv.symm

theorem terminal_sub (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (hr : Rich μ) (ht : 0 < t) (z v : Space d) (hf : Poly n f) (hu : TagFields g)
    (he : tagLaw μ z 1 t = law g) :
    terminal E μ z v t (fun x => f x-g x) = terminal E μ z v t f - terminal E μ z v t g := by
  have hY := at_zero E hd hs ht z v
  rw [he] at hY
  have hh : Tails (law g) := he ▸ hr.tail z t ht
  exact work_sub hY (velocity_lp E hd hs hr ht v) hf.smooth hu.smooth
    (fun i => hh.lp (hf.dx i)) (fun i => hu.field (.inl i))

#print axioms cloud_log
#print axioms terminal_sub

end Ray

end Dual

end
end Landau.Sharp
