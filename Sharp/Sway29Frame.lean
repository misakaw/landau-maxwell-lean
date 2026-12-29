module
public import Sharp.Sway29Base
public import Sharp.Flex29Path
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sway
open Flex AngleMix
variable {d : ℕ}
variable {n : ℕ} {w : Fin n → ℝ}

def boostVec (M Y V : Space d) : Space d := fun i => V i + M i * Y i
def boostMat (M : Space d) (Q P : Mat d) : Mat d :=
  Matrix.of fun i j => P i j + (M i + M j)*Q i j

theorem boostMat_eq (M : Space d) (Q P : Mat d) :
    boostMat M Q P = P + Matrix.diagonal M * Q + Q * Matrix.diagonal M := by
  ext i j
  rw [boostMat,Matrix.of_apply,Matrix.add_apply,Matrix.add_apply,
    Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

theorem boostMat_symm {Q P : Mat d} (hQ : Q.IsSymm) (hP : P.IsSymm) (M : Space d) :
    (boostMat M Q P).IsSymm := by
  change (boostMat M Q P)ᵀ = _
  ext i j
  simp only [Matrix.transpose_apply,boostMat,Matrix.of_apply,hQ.apply j i,hP.apply j i]
  ring


variable {C P : ℝ → Fin n → (Mat d)} {Y V H D : ℝ → Fin n → Space d}
variable {M : Space d} {r u : ℝ}

/-- C, Y and H are the covariance, mean and test in each component.
P, V and D are their velocities in a linear coordinate frame moving at
diagonal rate M. All regularity is local to the point of differentiation. -/
structure FrameAt (w : Fin n → ℝ) (M : Space d) (C P : ℝ → Fin n → (Mat d))
    (Y V H D : ℝ → Fin n → Space d) (r : ℝ) : Prop where
  proper : Proper w (C r)
  symm : ∀ i, (P r i).IsSymm
  cov : ∀ i, HasMatDerivAt (fun z => C z i) (boostMat M (C r i) (P r i)) r
  mean : ∀ i, HasPointDerivAt (fun z => Y z i) (boostVec M (Y r i) (V r i)) r
  test : ∀ i, HasPointDerivAt (fun z => H z i) (boostVec M (H r i) (D r i)) r
  dcov : ∀ i j k, ContinuousAt (fun z => P z i j k) r
  dmean : ∀ i j, ContinuousAt (fun z => V z i j) r
  dtest : ∀ i j, ContinuousAt (fun z => D z i j) r

theorem FrameAt.cont_cov (h : FrameAt w M C P Y V H D r) (i : Fin n) (j k : Fin d) :
    ContinuousAt (fun z => C z i j k) r := (h.cov i j k).continuousAt

theorem FrameAt.cont_mean (h : FrameAt w M C P Y V H D r) (i : Fin n) (j : Fin d) :
    ContinuousAt (fun z => Y z i j) r := (h.mean i j).continuousAt

theorem FrameAt.cont_test (h : FrameAt w M C P Y V H D r) (i : Fin n) (j : Fin d) :
    ContinuousAt (fun z => H z i j) r := (h.test i j).continuousAt

def Differential :=
  ∀ {n : ℕ} {w : Fin n → ℝ} {M : Space d} {C P : ℝ → Fin n → (Mat d)}
    {Y V H D : ℝ → Fin n → Space d} {u : ℝ},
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

end Sway
end
end Landau.Sharp
