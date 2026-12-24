module

public import Landau.Axes

@[expose] public section

/-! Centered second moments and their transformation to principal axes. -/

namespace Landau.Velocity.Principal
open MeasureTheory Matrix Set
open scoped Matrix ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {d : ℕ} (μ : Measure (Space d)) (c : Space d)

def center (i : Fin d) := firstMoment μ i / mass μ

def covariance : Mat d := Matrix.of fun i j => ∫ x, (x-c) i * (x-c) j ∂μ

def spread := ∫ x, r2 (x-c) ∂μ

theorem symmetric : (covariance μ c).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,star_trivial,covariance,Matrix.of_apply]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

variable {μ} [IsFiniteMeasure μ] (h : SecondMoments μ)
include h

theorem shifted_mem (i : Fin d) : MemLp (fun x => (x-c) i) 2 μ :=
  (h.velocity i).sub (memLp_const (c i))

theorem centered_mean (hm : 0 < mass μ) (i : Fin d) :
    Mean μ 0 (fun x => (x-center μ) i) := by
  have hp : Integrable (fun x : Space d => x i) μ := (h.velocity i).integrable (by norm_num)
  refine ⟨hp.sub (integrable_const _),?_⟩
  simp only [Pi.sub_apply]
  rw [integral_sub hp (integrable_const _),integral_const,smul_eq_mul]
  change firstMoment μ i - mass μ * (firstMoment μ i / mass μ) = 0
  field_simp
  ring

theorem covariance_mean (i j : Fin d) :
    Mean μ (covariance μ c i j) (fun x => (x-c) i * (x-c) j) :=
  ⟨(shifted_mem c h i).integrable_mul (shifted_mem c h j),rfl⟩

theorem spread_integrable : Integrable (fun x => r2 (x-c)) μ :=
  integrable_finsetSum _ fun i _ => (shifted_mem c h i).integrable_sq

theorem spread_pos (hd : 2 ≤ d) (ha : μ ≪ volume) (hm : 0 < mass μ) :
    0 < spread μ c := by
  have hn : μ ≠ 0 := by
    rintro rfl
    simp [mass,Measure.real] at hm
  let _ : NeZero μ := ⟨hn⟩
  let i : Fin d := ⟨0,by omega⟩
  have hl : ∀ x : Space d, 0 ≤ r2 (x-c) := fun x => r2_nonneg _
  refine lt_of_le_of_ne (integral_nonneg hl) ?_
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg hl (spread_integrable c h)).mp hz.symm
  obtain ⟨x,hx,hx'⟩ := ((ae_coord_ne i ha (c i)).and he).exists
  have hle : (x i-c i)^2 ≤ r2 (x-c) :=
    Finset.single_le_sum (f := fun j => ((x-c) j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)).not_ge (hle.trans_eq hx')

variable (R : Frame d) {b : ℝ}

theorem rotated_mean (hm : 0 < mass μ) (i : Fin d) :
    Mean μ 0 (fun x => (R.val *ᵥ (x-center μ)) i) := by
  have he := Mean.univ (fun j => (centered_mean h hm j).scale (R.val i j))
  simpa only [mul_zero,Finset.sum_const_zero,Matrix.mulVec,dotProduct] using he

theorem rotated_second (i j : Fin d) :
    Mean μ ((R.val * covariance μ c * R.valᵀ) i j)
      (fun x => (R.val *ᵥ (x-c)) i * (R.val *ᵥ (x-c)) j) := by
  have he := Mean.univ (fun l => Mean.univ (fun k =>
    (covariance_mean c h k l).scale (R.val i k * R.val j l)))
  refine (he.congr (g := fun x =>
    (R.val *ᵥ (x-c)) i * (R.val *ᵥ (x-c)) j) ?_).change_value ?_
  · intro x
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem changed_first (hm : 0 < mass μ) (hb : 0 < b) (i : Fin d) :
    (∫ x, (change R (center μ) hb).act x i ∂μ) = 0 := by
  simp_rw [apply_change,Pi.smul_apply,smul_eq_mul]
  rw [integral_const_mul,(rotated_mean h R hm i).value,mul_zero]

theorem changed_second (hb : 0 < b) (i j : Fin d) :
    (∫ x, (change R c hb).act x i * (change R c hb).act x j ∂μ) =
    b^2 * (R.val * covariance μ c * R.valᵀ) i j := by
  simp_rw [apply_change,Pi.smul_apply,smul_eq_mul,mul_mul_mul_comm b _ b,← sq]
  rw [integral_const_mul,(rotated_second c h R i j).value]

end
end Landau.Velocity.Principal
