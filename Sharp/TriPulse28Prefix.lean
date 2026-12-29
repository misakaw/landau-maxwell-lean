module
public import Sharp.TriPulse28Average
public import Sharp.TriPulse28Inject
public import Sharp.TriMoment28Blend
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriPulse
open Landau.Velocity.Atom Landau.Dynamics

variable {h q δ η t θ : ℝ}

open TriMoment TriMoment.Rotation
open HighLaw28 (phase angularFrequency)

open Arc (clock lost clock_start clock_end clock_range lost_range)
open TriMoment.Angular (jumps spin)
variable {N i : ℕ}

/-- Work in the frame of the rotations still to the right in the backward test.
Only the split transverse part of the covariance sees the frame angle. -/
def covAt (q δ η : ℝ) (N i : ℕ) (w : Outcomes i) (θ : ℝ) :=
  Estimates.width (clock q N i) • (1 : TriGauss.Mat) +
    (1-δ) • residue q N i w.2 + offAxis η q N i w.2 w.1 θ

def meanAt (q : ℝ) (N i : ℕ) (w : Outcomes i) (θ : ℝ) (X : V) :=
  linear q N i w.2 *ᵥ (cold (θ + spin (jumps q N) i w.1) *ᵥ X)

theorem cov_start (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N)
    (δ η θ : ℝ) (w : Outcomes 0) : covAt q δ η N 0 w θ = 0 := by
  simp [covAt,clock_start hq hn,Estimates.width,residue,offAxis]

theorem mean_start (q : ℝ) (N : ℕ) (θ : ℝ) (w : Outcomes 0) (X : V) :
    meanAt q N 0 w θ X = cold θ *ᵥ X := by
  simp [meanAt,linear,spin]

theorem cov_end (hn : 0 < N) (q δ η : ℝ) (w : Outcomes N) :
    covAt q δ η N N w 0 = physicalCov q δ η 1 N w.2 w.1 := by
  rw [covAt,clock_end q hn,physicalCov,blend,baseCov,smul_add,smul_smul,one_smul]
  have he : Estimates.width q • (1:TriGauss.Mat) =
      ((1-δ)*Estimates.width q) • (1:TriGauss.Mat) +
      (δ*Estimates.width q) • (1:TriGauss.Mat) := by
    rw [← add_smul,show (1-δ)*Estimates.width q + δ*Estimates.width q = Estimates.width q by ring]
  rw [he]
  abel

theorem mean_end (q : ℝ) (X : V) (j : Draw N) :
    meanAt q N N (decode N j) 0 X = physicalMean q N X (Angular.angle q N) j := by
  rw [meanAt,zero_add]
  rfl

theorem mean_step_at (q : ℝ) (N : ℕ) (X : V) (θ : ℝ) (j b c : Bool) (w : Outcomes i) :
    meanAt q N (i+1) (prepend j b c w) θ X =
      applyLetter (j,b) (lost q N i) *ᵥ meanAt q N i w
        (θ + signVal c (amp (lost q N i))) X := by
  simp only [meanAt,prepend,linear,spin,Fin.cons_zero,Fin.cons_succ,Matrix.mulVec_mulVec]
  rw [add_right_comm θ (signVal c (amp (lost q N i))),add_assoc,Matrix.mul_assoc]
  rfl

theorem cov_step_at (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N)
    (δ η θ : ℝ) (j b c : Bool) (w : Outcomes i) :
    covAt q δ η N (i+1) (prepend j b c w) θ =
      let h := lost q N i
      let A := applyLetter (j,b) h
      A * covAt q δ η N i w (θ + signVal c (amp h)) * Aᵀ +
        injectionCov δ η (clock q N i) h θ := by
  dsimp only
  simp only [covAt,prepend,offAxis,residue,Fin.cons_zero,Fin.cons_succ,
    Arc.clock_step hq hn,width_step,add_smul,smul_add,injectionCov,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    letter_right _ (lost_le hq hn i),smul_smul,signVal,amp,jumps]
  abel

#print axioms cov_end
#print axioms cov_step_at
#print axioms mean_step_at

end TriPulse
end
end Landau.Sharp
