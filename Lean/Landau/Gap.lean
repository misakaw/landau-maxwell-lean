module

public import Landau.UnboundedTests
public import Landau.GaussianL1
public import Landau.Recovery

@[expose] public section

/-!
# An exact sum of squares at a rough endpoint

For a normalized density the identity
4∫ Gᵢ² = 2 - Tᵢ + ∫(2Gᵢ + xᵢ√ρ)²
gives the lower bound and characterizes the equality case without
dividing by a temperature or by the density.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Angular
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {ρ : Space d → ℝ} {G : VectorField d} {μ : Measure (Space d)}

theorem Density.integrable_iff (h : Density ρ) {F : Space d → ℝ} :
    Integrable F (densityMeasure ρ) ↔ Integrable (fun x => ρ x * F x) := by
  rw [densityMeasure,integrable_withDensity_iff_integrable_smul₀'
    h.integrable.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (h.nonneg _),smul_eq_mul]

def velocityRoot (ρ : Space d → ℝ) (i : Fin d) (x : Space d) := sqrtDensity ρ x * x i

theorem Density.velocity_mean (h : Density ρ) (hs : SecondMoments (densityMeasure ρ)) (i : Fin d) :
    Mean volume (diagonal (densityMeasure ρ) i) (fun x => velocityRoot ρ i x ^ 2) := by
  have he (x : Space d) : velocityRoot ρ i x ^ 2 = ρ x * x i ^ 2 := by
    rw [velocityRoot,mul_pow,sqrtDensity,Real.sq_sqrt (h.nonneg x)]
  simp_rw [he]
  exact ⟨h.integrable_iff.mp (hs.mean_second i).integrable,
    (h.integral_formula (fun x => x i ^ 2)).symm.trans (hs.mean_second i).value⟩

theorem Density.velocity_mem (h : Density ρ) (hs : SecondMoments (densityMeasure ρ)) (i : Fin d) :
    MemLp (velocityRoot ρ i) 2 volume :=
  (memLp_two_iff_integrable_sq (h.sqrt_mem.aestronglyMeasurable.mul
    (continuous_apply i).aestronglyMeasurable)).mpr (h.velocity_mean hs i).integrable

theorem Density.pair_gradient (h : Density ρ) (hs : Standard (densityMeasure ρ))
    (hg : WeakGradient (sqrtDensity ρ) G) (hm : ∀ i, MemLp (fun x => G x i) 2 volume) (i : Fin d) :
    Mean volume (-1) (fun x => 2 * sqrtDensity ρ x * G x i * x i) := by
  let _ := hs.prob
  have h₀ := h.integrable_iff.mp (hs.mean_coord i).integrable
  have h₁ : Integrable (fun x => ρ x * X (.inl i) (fun y => y i) x) := by
    change Integrable (fun x => ρ x * D i (fun y => y i) x)
    simp only [D_coord,ite_true,mul_one]
    exact h.integrable
  have h₂ : Integrable (fun x => 2 * sqrtDensity ρ x * G x i * x i) := by
    refine (((h.velocity_mem hs.toSecondMoments i).integrable_mul (hm i)).const_mul 2).congr
      (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply,velocityRoot]
    ring
  refine ⟨h₂,?_⟩
  have he := h.global_parts hg hm (.inl i) (fun y => y i) (contDiff_apply ℝ _ i) h₀ h₁ h₂
  change (∫ x, 2 * sqrtDensity ρ x * G x i * x i) =
    -(∫ x, ρ x * D i (fun y => y i) x) at he
  simp only [D_coord,ite_true,mul_one,← h.mass_eq,hs.mass_one] at he
  exact he

def residual (ρ : Space d → ℝ) (G : VectorField d) (i : Fin d) (x : Space d) :=
  2 * G x i + velocityRoot ρ i x

def defect (ρ : Space d → ℝ) (G : VectorField d) (i : Fin d) :=
  ∫ x, residual ρ G i x ^ 2

theorem Density.residual_mean (h : Density ρ) (hs : Standard (densityMeasure ρ))
    (hg : WeakGradient (sqrtDensity ρ) G) (hm : ∀ i, MemLp (fun x => G x i) 2 volume) (i : Fin d) :
    Mean volume (componentEnergy G (.inl i) + 2*(-1) + diagonal (densityMeasure ρ) i)
      (fun x => residual ρ G i x ^ 2) := by
  have hi : Mean volume (componentEnergy G (.inl i)) (fun x => 4 * G x i ^ 2) :=
    (Mean.scale 4 (show Mean volume (∫ x, G x i ^ 2) (fun x => G x i ^ 2) from
      ⟨(hm i).integrable_sq,rfl⟩))
  refine ((hi.add ((h.pair_gradient hs hg hm i).scale 2)).add
    (h.velocity_mean hs.toSecondMoments i)).congr fun x => ?_
  unfold residual velocityRoot
  ring

theorem defect_nonneg (ρ : Space d → ℝ) (G : VectorField d) (i : Fin d) : 0 ≤ defect ρ G i :=
  integral_nonneg fun _ => sq_nonneg _

theorem Standard.trace_shift (h : Standard μ) :
    (∑ i, (diagonal μ i - 1)) = 0 := by
  rw [Finset.sum_sub_distrib,h.trace,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,sub_self]

theorem Density.weighted_residual (h : Density ρ) (hs : Standard (densityMeasure ρ)) (hd : 2 ≤ d)
    (hg : WeakGradient (sqrtDensity ρ) G) (hm : ∀ i, MemLp (fun x => G x i) 2 volume) (i : Fin d) :
    diffusivity (densityMeasure ρ) i * componentEnergy G (.inl i) =
      (1 - (d:ℝ)/order d * (diagonal (densityMeasure ρ) i-1)) +
      ((diagonal (densityMeasure ρ) i - 1)^2 / order d +
        diffusivity (densityMeasure ρ) i * defect ρ G i) := by
  rw [defect,(h.residual_mean hs hg hm i).value]
  have hq : (d:ℝ)-1 ≠ 0 := (order_pos hd).ne'
  unfold diffusivity order
  field_simp
  ring

end
end Landau.Velocity
