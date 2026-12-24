module

public import Landau.VelocitySlice
public import Landau.RootPlane

@[expose] public section

/-! Agreement between (5) and (15) in either ordering of the two axes. -/

namespace Landau.Velocity.Planar
open MeasureTheory Angular
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {i j : Fin 2} (hij : i ≠ j) (u : Space 2 → ℝ)
include hij

theorem sum_axes (a : Fin 2 → ℝ) : (∑ k, a k) = a i + a j := by
  have h : ({i,j} : Finset (Fin 2)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hij]
  rw [← h,Finset.sum_pair hij]

theorem half_axes (a : Arr 2) (hz : ∀ k, a k k = 0) (hs : a j i = a i j) :
    half a = a i j := by
  unfold half
  rw [sum_axes hij,sum_axes hij,sum_axes hij,hz,hz,hs]
  ring

theorem half_rot (f : Space 2 → ℝ) :
    half (fun k l => energy u (rot k l f)) = energy u (rot i j f) := by
  apply half_axes hij
  · intro k
    simp [same_rot,energy,bracket]
  · rw [rot_flip i j,energy_neg]

theorem nmean_two :
    Rotation.nMean u = energy u (rot i j (rot i j u)) := by
  unfold Rotation.nMean
  simp_rw [half_rot hij u]
  apply half_axes hij
  · intro k
    simp [same_rot,rot,D,energy,bracket]
  · rw [rot_flip i j u]
    have he (f : Space 2 → ℝ) : rot i j (fun x => -f x) = fun x => -rot i j f x := by
      funext x
      unfold rot
      rw [D_neg,D_neg]
      ring
    rw [he,energy_neg]

theorem grad_two (M : Fin 2 → ℝ) :
    half (costGrad u M) = M i*planeGradient u i j i + M j*planeGradient u i j j := by
  rw [half_axes hij (costGrad u M)]
  · exact sum_axes hij _
  · intro k
    simp [costGrad,plane_zero]
  · unfold costGrad
    simp_rw [grad_flip u i j]

variable {u} [IsProbabilityMeasure (law u)] (h : Regular u)
include h

omit [IsProbabilityMeasure (law u)] in
theorem hessian_two (M : Fin 2 → ℝ) :
    (∑ k, ∑ l, M k*M l*diagonalEnergy u k l) =
      M i^2*diagonalEnergy u i i + M j^2*diagonalEnergy u j j +
        2*M i*M j*diagonalEnergy u i j := by
  have he : diagonalEnergy u j i = diagonalEnergy u i j :=
    congrArg (energy u) (funext fun x => D_comm j i x h.smooth)
  rw [sum_axes hij,sum_axes hij,sum_axes hij,he]
  ring

theorem cross_two (M : Fin 2 → ℝ) :
    half (crossCost u M) = -(M i-M j)*bracket u (D j u) (D i (rot i j u)) := by
  have hc : coupling u j i = -coupling u i j := by
    unfold coupling
    rw [rot_flip i j,show D j (D i u) = D i (D j u) from funext fun x => D_comm j i x h.smooth]
    simp [bracket,neg_mul,integral_neg]
  rw [half_axes hij (crossCost u M)]
  · rw [(h.identity_seven i j).1]
    unfold crossCost coupling
    ring
  · intro k
    simp [crossCost]
  · unfold crossCost
    rw [hc]
    ring

theorem production_two :
    production u (diffusion u) 1 = (h.planarMoments i j).prod (temp u j) +
      (2 - temp u i - temp u j)*info u i := by
  unfold production fisher Rotation.vMean
  rw [half_rot hij,sum_axes hij]
  simp only [Plane.Moments.prod,Regular.planarMoments,Plane.Fields.moments,Regular.fields,
    ← bracket_inner,energy,diffusion,info]
  norm_num
  ring

theorem phi_two (ht : temp u i = 2 - temp u j) :
    phi u (diffusion u) 1 = (h.planarMoments i j).phi (temp u j) := by
  unfold phi
  rw [sum_axes hij,nmean_two hij,grad_two hij,hessian_two hij h,cross_two hij h]
  simp only [Plane.Moments.phi,Regular.planarMoments,Plane.Fields.moments,Regular.fields,
    ← bracket_inner,energy,diffusion,info,bCoef,planeGradient,diagonalEnergy,ht]
  norm_num
  ring

theorem planar_estimate (ht : ∑ k, temp u k = (2:ℝ)) (hc : temp u j ≤ 1)
    (hf : FourierBound i j (root u)) :
    phi u (diffusion u) 1 + 2*production u (diffusion u) 1 ≤
      -(production u (diffusion u) 1)^2 / 128 - ((1-temp u j)/temp u j)^2 / 128 := by
  rw [sum_axes hij] at ht
  have he : temp u i = 2 - temp u j := by linarith
  have hv := h.plane_from_spectral i j hij he hc (h.spectral_of_root i j hf)
  rw [phi_two hij h he,production_two hij h,show 2-temp u i-temp u j = 0 by linarith,
    zero_mul,add_zero]
  exact hv

end
end Landau.Velocity.Planar
