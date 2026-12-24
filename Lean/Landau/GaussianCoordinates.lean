module

public import Landau.GaussianStep

@[expose] public section

/-! The matrix of the linear image, and its actual Gaussian moments.
No invertibility or positive variance is needed for the polarization. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {μ : Measure (Space d)} {K : Diffusion d} {S : System d}

theorem Represents.transpose (h : Represents S K) (t : ℝ) (x : Space d) (i : Fin d)
    (b : Axis d) :
    oriented (fun a => S.noise a t x i) b = count d * K b t x i := by
  have hp := count_nonneg d
  cases b with
  | inl j =>
    rw [oriented,h.cart,Pi.smul_apply,smul_eq_mul,← mul_assoc,Real.mul_self_sqrt hp]
  | inr p =>
    rw [oriented,h.up,h.down,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,sub_neg_eq_add,
      mul_add,← mul_assoc,Real.mul_self_sqrt (by positivity : 0 ≤ count d / 2)]
    ring

theorem Represents.matrix (h : Represents S K) (t : ℝ) (x : Space d) (i j : Fin d) :
    (∑ a, S.noise a t x i * S.noise a t x j) =
      count d * ∑ b, K b t x i * K b t x j := by
  have hh := congrFun (h.apply (fun a => S.noise a t x i) t x) j
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,h.transpose,Finset.mul_sum,mul_assoc]
    using hh

theorem physicalK_covariance (hs : Standard μ) (hd : 2 ≤ d) (ht : 0 ≤ t)
    (x : Space d) (i j : Fin d) :
    (∑ b, physicalK μ b t x i * physicalK μ b t x j) =
    2 * (tensor x i j + if i = j then prescribed μ t i else 0) := by
  have : NeZero d := ⟨by omega⟩
  apply mul_left_cancel₀ (count_pos d).ne'
  rw [← (physical_rep μ).matrix]
  change (∑ a, maxwellNoise (prescribed μ) a t x i * maxwellNoise (prescribed μ) a t x j) = _
  rw [noise_covariance hd (hs.prescribed_allowed hd ht)]
  ring

def LinearNormal (μ : Measure (Space d)) (A : Axis d → Space d) : Prop :=
  ∀ L : Space d →L[ℝ] ℝ, μ.map L = gaussianReal 0 (∑ i, L (A i)^2).toNNReal

variable {A : Axis d → Space d}

theorem LinearNormal.gaussian (h : LinearNormal μ A) : IsGaussian μ :=
  isGaussian_of_map_eq_gaussianReal fun L => ⟨_,_,h L⟩

theorem LinearNormal.moments (h : LinearNormal μ A) (L : Space d →L[ℝ] ℝ) :
    MemLp L 2 μ ∧ (∫ x, L x ∂μ) = 0 ∧ variance L μ = ∑ b, L (A b) ^ 2 := by
  have hm : AEMeasurable L μ := L.continuous.aemeasurable
  have hg : MemLp id 2 (μ.map L) := by
    rw [h L]
    exact memLp_id_gaussianReal' _ (by norm_num)
  have he : (∫ x, id x ∂μ.map L) = 0 := by rw [h L]; exact integral_id_gaussianReal
  rw [integral_map hm measurable_id.aestronglyMeasurable] at he
  have hv := variance_map (X := id) measurable_id.aemeasurable hm
  rw [h L,variance_id_gaussianReal, Real.coe_toNNReal _ (Finset.sum_nonneg
    (fun _ _ => sq_nonneg _))] at hv
  exact ⟨hg.comp_of_map hm,he,hv.symm⟩

theorem LinearNormal.centered (h : LinearNormal μ A) (i : Fin d) : firstMoment μ i = 0 :=
  (h.moments (.proj i)).2.1

theorem LinearNormal.cov (h : LinearNormal μ A) (i j : Fin d) :
    rawMoment μ i j = ∑ b, A b i * A b j := by
  let P : Fin d → Space d →L[ℝ] ℝ := fun k => .proj k
  have := h.gaussian
  obtain ⟨hi,hmi,hvi⟩ := h.moments (P i)
  obtain ⟨hj,hmj,hvj⟩ := h.moments (P j)
  have ht := (h.moments (P i + P j)).2.2
  change variance (⇑(P i) + ⇑(P j)) μ = ∑ b, (P i (A b) + P j (A b)) ^ 2 at ht
  rw [variance_add hi hj,hvi,hvj,covariance_eq_sub hi hj,hmi,hmj,zero_mul,sub_zero] at ht
  have ha : (∑ b, (P i (A b) + P j (A b)) ^ 2) =
      (∑ b, P i (A b) ^ 2) + 2 * (∑ b, A b i * A b j) + (∑ b, P j (A b) ^ 2) := by
    simp only [P,ContinuousLinearMap.proj_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [ha] at ht
  change (∫ x, (⇑(P i) * ⇑(P j)) x ∂μ) = _
  linarith only [ht]

end
end Landau.Velocity.Walk
