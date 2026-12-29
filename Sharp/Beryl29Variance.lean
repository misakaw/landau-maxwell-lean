module
public import Sharp.Beryl29Bill
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Beryl
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}
open Flex (Mat)
open Sway (Track changeCov changeVec)
open scoped Matrix MatrixOrder
variable {x z L : Space d} {k : Fin d} {Q : Mat d}
open Branch (Mesh)
open Rim (Orth orbit later)
open Trace29 (pathHeatStep pathDriftStep rotatedFamily physicalStepVariance)
variable {m : Mesh d T} {w : m.Words}
open Arch (amount time start output point spread subtract scaleAt)
variable {ι : Type*} [Fintype ι] {J : Cloud ι d} {M : Space d} {ε η : ℝ}
open scoped BigOperators
open Arch (raw units raw_upper raw_floor)
open Keel (low high)
variable {b : Fin d} {W B : ℝ}
open Glide (Packet)
variable {μ : Measure (Space d)} {G : ℕ → Grid T} {a : ℕ → ℝ}
open Vista (travelTime loadAt spreadAt coldAt)
open Vane (packet sequence)
variable {A D r H : ℝ}
open Vista (rho deviation)

/-- A per-label bound on the squared difference of the two bridge
variances, using two estimates for the same prediction error. -/
def Predict (δ T : ℝ) (k : Fin d) (x : Space d) (W : ℝ) : Prop :=
  let j := beta d
  let S := spreadAt δ T k x
  let R := r2 (coldAt δ T k x)
  ∃ A B : ℝ, B ≤ R*(1-(rho j T)^2) ∧
    A ≤ S*R*(1-(rho j T)^2)+(rho j T)^2*R^2*deviation j T ∧
    A ≤ S^2/(2*j) ∧ W ≤ (j/S)^2*(A/9+4*S/45*B)

theorem Predict.bound (hu : Strip d T δ v) (h : Predict δ T k x W) :
    W ≤ allowance T k x := by
  obtain ⟨A,B,hB,hg,hh,hW⟩ := h
  have hr : 0 ≤ r2 (coldAt δ T k x) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact Vista.bridge (Rectangle.small hu.dim) hu.time hr (Vista.spread_one hu.dim δ T k x)
    (hu.cold_bound k x) hB hg hh hW

theorem Predict.loss (hu : Strip d T δ v) (h : Predict δ T k x W) (he : D ≤ 10/3*W) :
    D ≤ variance T k x :=
  he.trans (mul_le_mul_of_nonneg_left (h.bound hu) (by norm_num))

#print axioms Predict.loss

end Beryl
end
end Landau.Sharp
