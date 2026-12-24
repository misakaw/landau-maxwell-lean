module

public import Landau.GaussMoments
public import Landau.Evolution

@[expose] public section

/-! Second moments and the diffusion coefficients under Gaussian smoothing. -/

namespace Landau.Velocity
open MeasureTheory Set
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} (μ : Measure (Space d)) (i j : Fin d)
def firstMoment := ∫ y, y i ∂μ
def rawMoment := ∫ y, y i * y j ∂μ
def diagonal := rawMoment μ i i
def diffusivity := ((d:ℝ) - diagonal μ i)/order d

structure SecondMoments (μ : Measure (Space d)) : Prop where
  velocity : ∀ i, MemLp (fun y : Space d => y i) 2 μ

structure Standard (μ : Measure (Space d)) : Prop extends SecondMoments μ where
  prob : IsProbabilityMeasure μ
  centered : ∀ i, firstMoment μ i = 0
  diagonalized : ∀ i j, i ≠ j → rawMoment μ i j = 0
  trace : ∑ i, diagonal μ i = (d:ℝ)

def smoothedCoeff (M : Fin d → ℝ) (r s : ℝ) (i : Fin d) := r^2 * M i + s
def Rescaling (r s : ℝ) : Prop := 0 < r ∧ 0 < s ∧ r^2 + s = 1

variable {μ} {s : ℝ} (r : ℝ)

namespace SecondMoments
variable (h : SecondMoments μ)
include h

theorem mean_raw : Mean μ (rawMoment μ i j) (fun y => y i * y j) :=
  ⟨(h.velocity i).integrable_mul (h.velocity j),rfl⟩

theorem mean_second : Mean μ (diagonal μ i) (fun y => y i ^ 2) := by
  simpa only [pow_two,diagonal] using h.mean_raw i i

theorem diag_nonneg : 0 ≤ diagonal μ i := by
  rw [← (h.mean_second i).value]
  exact integral_nonneg fun _ => sq_nonneg _

theorem total : Mean μ (∑ i, diagonal μ i) r2 := Mean.univ fun i => h.mean_second i

variable [IsProbabilityMeasure μ]

theorem mean_coord : Mean μ (firstMoment μ i) (fun y => y i) :=
  ⟨(h.velocity i).integrable (by norm_num),rfl⟩

theorem mixed_first (hs : 0 < s) : Mean (law (logMix μ r s)) (r*firstMoment μ i)
    (fun x => x i) := by
  have h₁ := (Mean.const (μ := μ) 1).shift (mean_gauss_coord i hs) r
  have h₂ := ((h.mean_coord i).shift (mean_gauss d hs) r).scale r
  apply mean_logMix μ r hs
  refine ((h₁.add h₂).change_value (by ring)).congr fun p => ?_
  simp only [kernel,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem mixed_pair (hs : 0 < s) :
    Mean (law (logMix μ r s)) (r^2*rawMoment μ i j + if i = j then s else 0)
      (fun x => x i * x j) := by
  have h₁ := (Mean.const (μ := μ) 1).shift (mean_gauss_pair i j hs) r
  have h₂ := ((h.mean_coord i).shift (mean_gauss_coord j hs) r).scale r
  have h₃ := ((h.mean_coord j).shift (mean_gauss_coord i hs) r).scale r
  have h₄ := ((h.mean_raw i j).shift (mean_gauss d hs) r).scale (r^2)
  apply mean_logMix μ r hs
  refine ((((h₁.add h₂).add h₃).add h₄).change_value (by ring)).congr fun p => ?_
  simp only [kernel,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem mixed_second (hs : 0 < s) :
    Mean (law (logMix μ r s)) (r^2*diagonal μ i+s) (fun x => x i ^ 2) := by
  simpa only [pow_two,diagonal,ite_true] using h.mixed_pair i i r hs

theorem mixed_moments (hs : 0 < s) : SecondMoments (law (logMix μ r s)) where
  velocity k := (memLp_two_iff_integrable_sq (continuous_apply k).aestronglyMeasurable).mpr
    (h.mixed_second k r hs).integrable

theorem mixed_temp (hs : 0 < s) : temp (logMix μ r s) i = r^2*diagonal μ i + s := by
  rw [temp,energy_eq]
  exact (h.mixed_second i r hs).value

theorem mixed_diffusion (hd : 2 ≤ d) (hrs : Rescaling r s) :
    diffusion (logMix μ r s) = smoothedCoeff (diffusivity μ) r s := by
  ext i
  have hq : 0 < (d:ℝ)-1 := order_pos hd
  unfold diffusion smoothedCoeff diffusivity order
  rw [h.mixed_temp i r hrs.2.1]
  field_simp
  linear_combination -(d:ℝ)*hrs.2.2

end SecondMoments

namespace Standard
variable (h : Standard μ)
include h

theorem second_bound : diagonal μ i ≤ (d:ℝ) := by
  rw [← h.trace]
  exact Finset.single_le_sum (fun i _ => h.diag_nonneg i) (Finset.mem_univ i)

theorem total : Mean μ (d:ℝ) r2 := h.toSecondMoments.total.change_value h.trace

theorem mixed_trace (hrs : Rescaling r s) :
    ∑ i, temp (logMix μ r s) i = (d:ℝ) := by
  let _ := h.prob
  simp_rw [fun i => h.mixed_temp i r hrs.2.1]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,h.trace,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  linear_combination (d:ℝ)*hrs.2.2

theorem mixed_standard (hrs : Rescaling r s) : Standard (law (logMix μ r s)) := by
  let _ := h.prob
  refine ⟨h.mixed_moments r hrs.2.1,prob_logMix μ r hrs.2.1,?_,?_,h.mixed_trace r hrs⟩
  · intro i
    unfold firstMoment
    rw [(h.mixed_first i r hrs.2.1).value,h.centered,mul_zero]
  · intro i j hij
    unfold rawMoment
    rw [(h.mixed_pair i j r hrs.2.1).value,h.diagonalized i j hij,ite_eq_right hij,mul_zero,add_zero]

end Standard
end
end Landau.Velocity
