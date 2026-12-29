module
public import Sharp.TriEntropy28Values
public import Sharp.TriMoment28Align
public import Sharp.TriSpeed28Path
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open TriMoment TriMoment.Rotation
variable {C P : ℝ → Fin n → TriGauss.Mat} {Y V H D : ℝ → Fin n → Point3}
variable {M : Point3} {r u : ℝ}

/-- C, Y and H are the covariance, mean and test in each component.
P, V and D are their velocities in a linear coordinate frame moving at
diagonal rate M. All regularity is local to the point of differentiation. -/
structure FrameAt (w : Fin n → ℝ) (M : Point3) (C P : ℝ → Fin n → TriGauss.Mat)
    (Y V H D : ℝ → Fin n → Point3) (r : ℝ) : Prop where
  proper : Proper w (C r)
  symm : ∀ i, (P r i).IsSymm
  cov : ∀ i, HasMatDerivAt (fun z => C z i) (boostMat M (C r i) (P r i)) r
  mean : ∀ i, HasPointDerivAt (fun z => Y z i) (boostVec M (Y r i) (V r i)) r
  test : ∀ i, HasPointDerivAt (fun z => H z i) (boostVec M (H r i) (D r i)) r
  dcov : ∀ i j k, ContinuousAt (fun z => P z i j k) r
  dmean : ∀ i j, ContinuousAt (fun z => V z i j) r
  dtest : ∀ i j, ContinuousAt (fun z => D z i j) r

theorem FrameAt.cont_cov (h : FrameAt w M C P Y V H D r) (i : Fin n) (j k : Fin 3) :
    ContinuousAt (fun z => C z i j k) r := (h.cov i j k).continuousAt

theorem FrameAt.cont_mean (h : FrameAt w M C P Y V H D r) (i : Fin n) (j : Fin 3) :
    ContinuousAt (fun z => Y z i j) r := (h.mean i j).continuousAt

theorem FrameAt.cont_test (h : FrameAt w M C P Y V H D r) (i : Fin n) (j : Fin 3) :
    ContinuousAt (fun z => H z i j) r := (h.test i j).continuousAt

def Differential :=
  ∀ {n : ℕ} {w : Fin n → ℝ} {M : Point3} {C P : ℝ → Fin n → TriGauss.Mat}
    {Y V H D : ℝ → Fin n → Point3} {u : ℝ},
    (∀ᶠ r in 𝓝 u, FrameAt w M C P Y V H D r) →
    HasDerivAt (fun z => action w (C z) (Y z) (H z))
      (action w (C u) (Y u) (D u) + feedback w (C u) (Y u) (H u) (V u) (P u)) u

theorem frame_interval (h : ∀ᶠ r in 𝓝 u, FrameAt w M C P Y V H D r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Icc (u-ε) (u+ε), FrameAt w M C P Y V H D r := by
  obtain ⟨ε,he,hs⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨ε/2,half_pos he,fun r hr => hs ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith only [he,hr.1,hr.2]

#print axioms frame_interval

end TriEntropy
end
end Landau.Sharp
