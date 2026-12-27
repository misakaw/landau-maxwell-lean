module
public import Sharp.TagFields
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


/-- Approximation at the level of the first-order fields only. No
integrability hypothesis on the value of a log-density is imposed. -/
structure TagApprox (F : ℕ → Space d → ℝ) (f : Space d → ℝ) : Prop where
  smooth : ∀ n, ContDiff ℝ ∞ (F n)
  bound : ∀ c : Channel d, ∃ B : ℝ, ∀ n x, |X c (F n) x| ≤ B + |X c f x|
  limit : ∀ (c : Channel d) x, Tendsto (fun n => X c (F n) x) atTop (𝓝 (X c f x))

variable {f : Space d → ℝ}

theorem tag_cut_bound (c : Channel d) :
    ∃ B : ℝ, ∀ n (x : Space d), |X c (cut n) x| ≤ B := by
  rcases c with i|⟨i,j⟩
  · obtain ⟨B,hB⟩ := D_cut_bound (d := d)
    exact ⟨B,hB i⟩
  · exact ⟨0,fun n x => by change |rot i j (cut n) x| ≤ 0; rw [rot_cut,abs_zero]⟩

theorem tag_cut_limit (c : Channel d) (x : Space d) :
    Tendsto (fun n => X c (cut n) x) atTop (𝓝 0) := by
  rcases c with i|⟨i,j⟩
  · exact D_cut_limit i x
  · change Tendsto (fun n => rot i j (cut n) x) atTop (𝓝 0)
    simp only [rot_cut]
    exact tendsto_const_nhds

theorem tag_clip_approx (hf : ContDiff ℝ ∞ f) {K : ℝ} (hK : ∀ x, |f x| ≤ K) :
    TagApprox (fun n => clip n f) f where
  smooth n := clip_smooth n hf
  bound c := by
    obtain ⟨B,hB⟩ := tag_cut_bound c
    refine ⟨B*K,fun n x => ?_⟩
    unfold clip
    rw [X_mul c (smooth_cut n) hf]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (hB n x) (hK x) (abs_nonneg _) ((abs_nonneg _).trans (hB n x))
    · rw [abs_mul,abs_of_nonneg (show 0 ≤ cut n x from bump.nonneg)]
      exact mul_le_of_le_one_left (abs_nonneg _) bump.le_one
  limit c x := by
    have h := ((tag_cut_limit c x).mul_const (f x)).add
      ((cut_limit x).mul_const (X c f x))
    rw [zero_mul,one_mul,zero_add] at h
    exact h.congr fun n => (X_mul c (smooth_cut n) hf x).symm

def tagRange (n : ℕ) (r : ℝ) := ((n:ℝ)+1)*Real.sin (r/((n:ℝ)+1))

theorem tagRange_bound (n : ℕ) (r : ℝ) : |tagRange n r| ≤ (n:ℝ)+1 := by
  rw [tagRange,abs_mul,abs_of_pos (by positivity : (0:ℝ)<n+1)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

theorem tagRange_deriv (n : ℕ) (r : ℝ) :
    HasDerivAt (tagRange n) (Real.cos (r/((n:ℝ)+1))) r := by
  refine ((((hasDerivAt_id' r).div_const ((n:ℝ)+1)).sin).const_mul ((n:ℝ)+1)).congr_deriv ?_
  field_simp

theorem tagRange_D (hf : ContDiff ℝ ∞ f) (n : ℕ) (i : Fin d) (x : Space d) :
    D i (tagRange n ∘ f) x = Real.cos (f x/((n:ℝ)+1))*D i f x := by
  unfold D
  rw [((tagRange_deriv n _).comp_hasFDerivAt x
    (hf.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

theorem tagRange_X (hf : ContDiff ℝ ∞ f) (n : ℕ) (c : Channel d) (x : Space d) :
    X c (tagRange n ∘ f) x = Real.cos (f x/((n:ℝ)+1))*X c f x := by
  rcases c with i|⟨i,j⟩
  · exact tagRange_D hf n i x
  · simp only [X,direction,Direction.act,rot,tagRange_D hf]
    ring

theorem tag_range_approx (hf : ContDiff ℝ ∞ f) :
    TagApprox (fun n => tagRange n ∘ f) f where
  smooth n := (show ContDiff ℝ ∞ (tagRange n) by unfold tagRange;fun_prop).comp hf
  bound c := by
    refine ⟨0,fun n x => ?_⟩
    rw [tagRange_X hf,abs_mul,zero_add]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  limit c x := by
    have hu : Tendsto (fun n : ℕ => f x/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hh := ((Real.continuous_cos.tendsto 0).comp hu).mul_const (X c f x)
    rw [Real.cos_zero,one_mul] at hh
    exact hh.congr fun n => (tagRange_X hf n c x).symm

#print axioms tag_clip_approx
#print axioms tag_range_approx

end
end Landau.Sharp
