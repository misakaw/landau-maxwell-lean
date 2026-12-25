module

public import Landau.TwoBeams
public import Landau.AtomicResult

@[expose] public section

namespace Landau.Velocity.Twin
open MeasureTheory Set Filter Topology Atom Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h r s : ℝ}

/-- The extra Gaussian variance divided by the squared spatial scale is
one on the exceptional axis and at most one on the other axes. -/
theorem noise_ratio (μ : Measure (Space d)) (hh : 0 < h) (hu : h ≤ 1) (j : Fin d) :
    h^2 / (width μ h j)^2 ≤ 1 := by
  unfold width
  split
  · rw [div_self (by positivity)]
  rw [Real.sq_sqrt hh.le, div_le_iff₀ hh]
  nlinarith

theorem noise_mean (μ : Measure (Space d)) (hh : 0 < h) (hu : h ≤ 1) :
    ∃ B : ℝ, B ≤ d ∧ Mean volume B
      (fun v => r2 (toAtom μ 0 h v) * gauss (h^2) v) := by
  have hi (j : Fin d) : Mean volume (h^2 / (width μ h j)^2)
      (fun x : Space d => (toAtom μ 0 h x j)^2 * gauss (h^2) x) := by
    have hm := (mean_gauss_pair j j (sq_pos_of_pos hh)).div ((width μ h j)^2)
    rw [ite_eq_left rfl] at hm
    apply hm.congr
    intro x
    simp only [toAtom,Pi.zero_apply,sub_zero,div_pow]
    ring
  refine ⟨_,?_,(Mean.univ hi).congr (fun v => ?_)⟩
  · simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => noise_ratio μ hh hu j)
  · rw [r2,Finset.sum_mul]

theorem shift_bound (μ : Measure (Space d)) (z : Space d)
    (hr : Rescaling r (h^2)) (y v : Space d) :
    r2 (toAtom μ (r • z) h v) ≤
      2 * (r2 (toAtom μ z h y) + r2 (toAtom μ 0 h (v - r • y))) := by
  have he : toAtom μ (r • z) h v =
      r • toAtom μ z h y + toAtom μ 0 h (v - r • y) := by
    ext j
    simp only [toAtom,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.zero_apply,
      Pi.sub_apply,sub_zero]
    ring
  rw [he]
  apply (r2_triangle _ _).trans
  rw [r2_smul]
  have hle : r^2 ≤ 1 := by nlinarith [hr.2.2]
  have hm := mul_le_of_le_one_left (r2_nonneg (toAtom μ z h y)) hle
  linarith

variable [NeZero d]


/-- The second moment in anisotropic coordinates stays bounded after adding
independent Gaussian noise of standard deviation h to the contracted branch. -/
theorem branch_moment (μ : Measure (Space d)) (z : Space d) :
    ∃ K : ℝ, ∀ h ∈ Ioc (0:ℝ) 1, ∀ r : ℝ, Rescaling r (h^2) →
      let g := fun v => r2 (toAtom μ (r • z) h v) * mix (component μ h z) r (h^2) v
      Integrable g ∧ (∫ v, g v) ≤ K := by
  obtain ⟨K,hK⟩ := local_moments μ z
  refine ⟨2*(K+d),fun h hh r hr => ?_⟩
  obtain ⟨hi,hb⟩ := hK h ⟨hh.1.le,hh.2⟩
  let P := component μ h z
  let F := fun y => r2 (toAtom μ z h y)
  have hle (v : Space d) : r2 v ≤ weight v := le_add_of_nonneg_left zero_le_one
  have hi' : Integrable r2 (localLaw μ z h) :=
    hi.mono' smooth_r2.continuous.aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs,abs_of_nonneg (r2_nonneg _)]
      exact hle v)
  have hm : Mean P (∫ y, r2 y ∂localLaw μ z h) F := by
    unfold P component
    constructor
    · rw [(from_embedding μ z hh.1).integrable_map_iff]
      simpa only [F,Function.comp_def,to_from μ z hh.1] using hi'
    · rw [(from_embedding μ z hh.1).integral_map]
      simp only [F,to_from μ z hh.1]
  have hk := (integral_mono hi' hi hle).trans hb
  obtain ⟨B,hB,hG⟩ := noise_mean μ hh.1 hh.2
  have hdom := (((hm.shift (mean_gauss d hr.2.1) r).add
    ((Mean.const (μ := P) 1).shift hG r)).scale 2)
  let cost := fun v => r2 (toAtom μ (r • z) h v)
  let G := fun p : Space d × Space d => cost p.2 * kernel r (h^2) p.2 p.1
  have major (p : Space d × Space d) : ‖G p‖ ≤
      2 * (F p.1 * gauss (h^2) (p.2 - r • p.1) +
      1 * (r2 (toAtom μ 0 h (p.2 - r • p.1)) * gauss (h^2) (p.2 - r • p.1))) := by
    unfold G cost
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (r2_nonneg _) (kernel_pos _ _ _ hr.2.1).le)]
    unfold kernel F
    rw [one_mul,← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (shift_bound μ z hr p.1 p.2) (gauss_pos _ hr.2.1).le
  have hcont : Continuous G := by
    unfold G cost kernel
    exact (smooth_r2.continuous.comp ((toAtom_cont μ _ _).comp continuous_snd)).mul
      ((smooth_gauss _).continuous.comp (by fun_prop))
  have hg : Integrable G (P.prod volume) :=
    hdom.integrable.mono' hcont.aestronglyMeasurable (ae_of_all _ major)
  have hg' : Mean (P.prod volume) (∫ p, G p ∂P.prod volume) G := ⟨hg,rfl⟩
  have hout : Mean volume (∫ p, G p ∂P.prod volume) (fun v => cost v * mix P r (h^2) v) :=
    hg'.marginal.congr (fun v => by simp only [G,mix,integral_const_mul])
  refine ⟨hout.integrable,hout.value.le.trans ?_⟩
  apply (integral_mono hg hdom.integrable (fun v =>
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact major v))).trans
  rw [hdom.value]
  linarith

end
end Landau.Velocity.Twin
