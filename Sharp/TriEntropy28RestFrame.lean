module
public import Sharp.TriEntropy28Comoving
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

theorem FrameAt.move (h : FrameAt w M C P Y V H D r) (u : ℝ) :
    FrameAt w 0 (movingCov M u C) (movingCov M u P) (movingVec M u Y)
      (movingVec M u V) (movingVec M u H) (movingVec M u D) r := by
  refine ⟨h.proper.change (comoving_positive M u r), fun i => change_symm (h.symm i) _,
    fun i => movingCov_deriv i u (h.cov i),fun i => movingVec_deriv i u (h.mean i),
    fun i => movingVec_deriv i u (h.test i),?_,?_,?_⟩
  · intro i j k
    simp only [movingCov,change_entry]
    exact (((comoving_deriv M u r j).continuousAt).mul (h.dcov i j k)).mul
      (comoving_deriv M u r k).continuousAt
  · intro i j
    simp only [movingVec,change_coord]
    exact ((comoving_deriv M u r j).continuousAt).mul (h.dmean i j)
  · intro i j
    simp only [movingVec,change_coord]
    exact ((comoving_deriv M u r j).continuousAt).mul (h.dtest i j)

def RestDerivative :=
  ∀ {n : ℕ} {w : Fin n → ℝ} {C P : ℝ → Fin n → TriGauss.Mat}
    {Y V H D : ℝ → Fin n → Point3} {u : ℝ},
    (∀ᶠ r in 𝓝 u, FrameAt w 0 C P Y V H D r) →
    HasDerivAt (fun z => action w (C z) (Y z) (H z))
      (action w (C u) (Y u) (D u) + feedback w (C u) (Y u) (H u) (V u) (P u)) u

#print axioms FrameAt.move

end TriEntropy
end
end Landau.Sharp
