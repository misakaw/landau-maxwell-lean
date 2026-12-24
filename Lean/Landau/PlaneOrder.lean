module

public import Landau.Decay

@[expose] public section

/-! Reversing the ordered orthonormal pair changes only the sign of the
anisotropy. This also transports the full Fourier domain. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ}

variable {g : Space d → ℝ} {i j : Fin d}

theorem spin_reverse_twice (i j : Fin d) (g : Space d → ℝ) :
    rot j i (rot j i g) = rot i j (rot i j g) := by
  rw [rot_flip i j (rot j i g),rot_flip i j g]
  generalize rot i j g = f
  ext x
  simp only [rot,D_neg]
  ring

theorem FourierDomain.reverse (h : FourierDomain i j g) : FourierDomain j i g := by
  refine ⟨h.smooth,h.l2,h.grad,h.hess,?_,?_,?_⟩
  · rw [rot_flip i j]
    exact h.spin.neg
  · intro k
    rw [rot_flip i j,D_neg]
    exact (h.mixed k).neg
  · rw [spin_reverse_twice]
    exact h.twice

theorem FourierBound.reverse (h : FourierBound i j g) : FourierBound j i g := by
  have hn (f : Space d → ℝ) : normSq (fun x => -f x) = normSq f := by
    simp only [normSq,neg_sq]
  have hG : planeG j i g = planeG i j g := by
    rw [planeG,spin_reverse_twice,rot_flip i j g,hn]
    rfl
  have hB : planeB j i g = planeB i j g := by
    unfold planeB
    rw [rot_flip i j,D_neg,D_neg,hn,hn,add_comm]
  have hM : planeM j i g = planeM i j g := by
    unfold planeM
    simp only [add_comm]
  have hD : |planeDelta j i g| = |planeDelta i j g| := abs_sub_comm _ _
  rw [FourierBound,hG,hB,hM,hD]
  exact h

theorem both_axes
    (h : ∀ g : Space 2 → ℝ, FourierDomain 0 1 g → FourierBound 0 1 g) :
    PlanarSpectralEstimate := by
  intro i j hij g hg
  have he : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h g hg
  · exact (h g hg.reverse).reverse


end
end Landau.Velocity
