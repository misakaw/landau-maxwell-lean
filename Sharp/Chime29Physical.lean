module
public import Sharp.Chime29Endpoint
public import Sharp.Lift29HotSigned
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Chime
variable {d : ℕ}

open HighLaw28 (phase)
variable {μ : Measure (Space d)} {ρ : ℕ → Measure (Space d)} {n m : ℕ} {k : Fin d}
open Landau.Sharp.Dual
open Glide Flex
variable {L c : ℝ} {B : Packet d} {R : ℕ → Packet d} {f : Space d → ℝ}
open Dual.SplitHeat Landau.Velocity.Atom Landau.Angular
variable {W : Hot.Form d} {a : ℝ}
open Landau.Dynamics Landau.Velocity.Walk
variable [NeZero d] {ι : Type*} [Fintype ι] {J : Cloud ι d}
  {U : ι → ℝ → Hot.Form d} {T : ℝ}

theorem Endpoint.physical (hd : 2 ≤ d) (hs : Standard J.start)
    (hT : 0 < T) (hw : Hot.Laws U J k T) (i : ι)
    (h : Endpoint R (tagFlow J i T) (U i T) a) :
    Tendsto (fun m => (R m).cost k) atTop
      (𝓝 (a*U i T (D k (tagLogKernel J 0 T i)))) := by
  have hm : MinDiffusion J.start 0 := ⟨le_rfl,zero_le_one,hs.diffusivity_nonneg hd⟩
  have hu := tag_logs_of_deriv hd hs hm (fun j =>
    tag_branch_derivative hd hs hm (J.z j)) hT i
  have hr := rich hd hs
  have ht : Tails (tagFlow J i T) := hr.tail _ T hT
  have hh : Detect (tagFlow J i T) := hr.detect _ T hT
  have hp : IsProbabilityMeasure (tagFlow J i T) :=
    (CommonLinear.prescribed_law hd hs (dirac_second (J.z i)) zero_lt_one).prob T hT.le
  have hW := (hw i).terminal
  rw [hu.2] at h ht hh hp hW
  exact h.cost hd ht hh hu.1.smooth hW hu.1.field k

/-- Identification with the unique signed observable, with arbitrary
tagged motions subject to the polynomial convergence requirements. -/
theorem physical {A : ι → ℕ → Packet d} (hd : 2 ≤ d) (hs : Standard J.start)
    (hT : 0 < T) (hw : Hot.Laws U J k T)
    (h : ∀ i, Endpoint (A i) (tagFlow J i T) (U i T) 2) :
    Tendsto (fun m => ∑ i, J.p i*(A i m).cost k) atTop (𝓝 (Hot.payment J k T)) := by
  rw [Hot.payment_eq hw hd hs hT,Hot.cross,Finset.mul_sum]
  refine tendsto_finsetSum _ fun i _ => ?_
  rw [mul_left_comm (2:ℝ) (J.p i)]
  exact ((h i).physical hd hs hT hw i).const_mul (J.p i)

#print axioms Endpoint.physical
#print axioms physical

end Chime
end
end Landau.Sharp
