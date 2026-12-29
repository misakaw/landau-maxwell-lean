module
public import Sharp.Rim29Track
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Rim
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open Branch Stage Roll
open Flex (Mat)
open Trace29 (rotatedDiag rotatedFamily)
open scoped Matrix BigOperators
variable {μ : Measure (Space d)} {T r t h s : ℝ}
  {x z : Space d} {k : Fin d} {i n : ℕ} {A B : Mat d} {g : Grid T}
open Trace29 (pathHeatStep pathDriftStep physicalStepVariance rotatedPerturbation)
open BeamModel (beta)
variable {δ θ : ℝ} {a : Space d}
open Sway (Track)
open scoped MatrixOrder
variable {O : Fin g.size → Mat d}
variable {m : Mesh d T} {c : ℝ} {Q : Mat d}

theorem unscale (hc : 0 < c) (hQ : (c⁻¹ • Q).PosDef) : Q.PosDef := by
  have he := hQ.smul hc
  rwa [smul_smul,mul_inv_cancel₀ hc.ne',one_smul] at he

theorem ratio (A : Mat d) (hQ : Q.PosDef) (hS : (c • Q).PosDef) :
    (c • A)*(c • Q)⁻¹ = A*Q⁻¹ := by
  have he : A*Q⁻¹*(c • Q) = c • A := by
    rw [Matrix.mul_smul,mul_assoc,Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit),mul_one]
  rw [← he,mul_assoc,Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit),mul_one]

theorem same_trace (A : Mat d) (hQ : Q.PosDef) (hS : (c • Q).PosDef) :
    Matrix.trace ((c • A)*(c • Q)⁻¹*(c • A)*(c • Q)⁻¹) =
      Matrix.trace (A*Q⁻¹*A*Q⁻¹) := by
  rw [mul_assoc _ (c • A) _,ratio _ hQ hS,mul_assoc _ A _]

def within (g : Grid T) (k : Fin d) (δ : ℝ) (a : Space d) (θ : ℝ)
    (O : Fin g.size → Mat d) : Prop :=
  let B := rotatedPerturbation O (drift d g) a
  let Q := rotatedFamily O (variance k g δ a θ)
  Matrix.trace (B*Q⁻¹*B*Q⁻¹) ≤ 3*δ^2

theorem rate_le (ht : 0 < T) (hp : Sway.Proper (track m k x δ a).w
    ((track m k x δ a).C θ))
    (hb : ∀ i, within m.grid k δ a θ (axes m k i)) :
    (track m k x δ a).rate θ ≤ 3*δ^2/2 := by
  let R := track m k x δ a
  have he : ∑ i, R.w i * (3*δ^2/2) = 3*δ^2/2 := by
    rw [← Finset.sum_mul,hp.tot,one_mul]
  refine le_trans (b := ∑ i, R.w i * (3*δ^2/2)) ?_ he.le
  rw [Sway.Track.rate,Sway.cost]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp.wt i)
  change vdot (0 : Space d) _ + Matrix.trace (P m.grid a (axes m k i) *
    (C k m.grid δ a (axes m k i) θ)⁻¹ * P m.grid a (axes m k i) *
    (C k m.grid δ a (axes m k i) θ)⁻¹)/2 ≤ _
  simp only [vdot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add]
  have hs : (C k m.grid δ a (axes m k i) θ).PosDef := hp.spd i
  unfold C at hs
  rw [P,C,same_trace _ (unscale (sq_pos_of_pos (scale_range ht).1) hs) hs]
  exact div_le_div_of_nonneg_right (hb i) zero_le_two

#print axioms same_trace
#print axioms rate_le

end Rim
end
end Landau.Sharp
