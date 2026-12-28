module
public import Sharp.BlurInnovation28
public import Sharp.ScaleCov28Formula
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur

open Landau.Dynamics Landau.Velocity.Atom

variable {x y z : Space d} {α β q δ : ℝ}

variable [NeZero d] {E : Experiment d} {ρ : Measure (Space d)}
    {V : World d → Space d} {ι : Type*} [Fintype ι] {A : Cloud ι d}
    {u : ι → Space d → ℝ} {i j : Fin d}

variable (H : Interpolation ρ A.start a δ)
include H


theorem Interpolation.side_law (E : Experiment d) (j : Fin d) :
    SideLaw E ρ A.start j :=
  fun i s t hs ht => Shift.sideCentered_mixed_formula E H.dim H.ref H.input j i s t hs ht

/-- Signed dissipation estimate, with the innovation and the transverse
covariance computed under the actual path law. -/
theorem Interpolation.estimate (E : Experiment d) (hδ : 0 < δ) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hn : MomentFlow ν) (he : ν 0 = A.start)
    (j : Fin d) (c : ℝ) (B : Space d) :
    dissipationAt ν t ≤ (∑ i, cost H t j i c (B i) (tagInfo A (tagLogKernel A 0 t) i)) +
      c * deriv (Shift.cloudEnergy A j t) 1 :=
  H.signed_price j (H.side_law E j) hδ ht ht' hn he
    (H.innovation E hδ ht (Shift.actual_logs H.dim H.input ht)) c B

#print axioms Interpolation.estimate

end Blur

end
end Landau.Sharp
