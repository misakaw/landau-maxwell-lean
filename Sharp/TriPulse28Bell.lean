module
public import Sharp.TriPulse28Prefix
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

def bell (q δ η : ℝ) (N i : ℕ) (X : V) (θ : ℝ) (k : V) (w : Outcomes i) :=
  atten (covAt q δ η N i w θ) k * TriLaw.wave k (meanAt q N i w θ X)

def tree (q δ η : ℝ) (N i : ℕ) (X : V) (θ : ℝ) (k : V) :=
  drawMean (bell q δ η N i X θ k)

def backward (δ η q h : ℝ) (F : ℝ → V → ℂ) (θ : ℝ) (k : V) :=
  (dampFactor δ η q h (tilt θ k):ℂ) *
    (half fun j => half fun b => half fun c =>
      F (θ+signVal c (amp h)) (hot j b h k))

theorem backward_eq (δ η q h θ : ℝ) (k : V) (F : V → ℂ) :
    backward δ η q h (fun a v => F (tilt a v)) θ k = jump δ η q h θ k F := rfl

theorem wave_transpose (A : TriGauss.Mat) (k x : V) :
    TriLaw.wave k (A *ᵥ x) = TriLaw.wave (Aᵀ *ᵥ k) x := by
  rw [TriLaw.wave,TriLaw.wave,transpose_phase]

theorem bell_step (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N)
    (δ η : ℝ) (X : V) (θ : ℝ) (k : V) (j b c : Bool) (w : Outcomes i) :
    bell q δ η N (i+1) X θ k (prepend j b c w) =
      (dampFactor δ η (clock q N i) (lost q N i) (tilt θ k) : ℂ) *
      bell q δ η N i X (θ + signVal c (amp (lost q N i))) (hot j b (lost q N i) k) w := by
  rw [bell,cov_step_at hq hn,mean_step_at]
  dsimp only
  rw [atten_update,wave_transpose,mul_assoc]
  rfl

theorem tree_start (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N)
    (δ η : ℝ) (X : V) (θ : ℝ) (k : V) :
    tree q δ η N 0 X θ k = TriLaw.wave (tilt θ k) X := by
  have ha : atten 0 k = 1 := by simp [atten,quad,phase]
  unfold tree bell
  simp only [cov_start hq hn,mean_start,ha,one_mul,mean_const,tilt_wave]

theorem tree_step (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N)
    (δ η : ℝ) (i : ℕ) (X : V) (θ : ℝ) (k : V) :
    tree q δ η N (i+1) X θ k =
      backward δ η (clock q N i) (lost q N i) (tree q δ η N i X) θ k := by
  rw [tree,mean_step]
  simp only [bell_step hq hn,mean_mul,half_mul]
  rfl

#print axioms tree_start
#print axioms tree_step

end TriPulse
end
end Landau.Sharp
