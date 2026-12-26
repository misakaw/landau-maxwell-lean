module
public import Sharp.SineLaw
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

@[expose] public section
namespace Landau.Sharp
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def pinned {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  B t ω - (t : ℝ) * B 1 ω

theorem pinned_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (s t : ℝ≥0) (hs : s ≤ 1) (ht : t ≤ 1) :
    cov[pinned B s, pinned B t; P] = min (s : ℝ) (t : ℝ) - s * t := by
  have hsM : MemLp (B s) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have htM : MemLp (B t) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have h1M : MemLp (B 1) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two
  change cov[B s - (fun ω => (s : ℝ) * B 1 ω),
    B t - (fun ω => (t : ℝ) * B 1 ω); P] = _
  rw [covariance_sub_sub hsM (h1M.const_mul _) htM (h1M.const_mul _)]
  rw [covariance_const_mul_right, covariance_const_mul_left,
    covariance_const_mul_left, covariance_const_mul_right]
  rw [hB.covariance_eval s t, hB.covariance_eval s 1, hB.covariance_eval 1 t,
    hB.covariance_eval 1 1]
  · simp only [min_eq_left (by exact_mod_cast hs), min_eq_right (by exact_mod_cast ht), min_self]
    rw [NNReal.coe_min]
    norm_num
    ring
end

theorem pinned_gaussianProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    IsGaussianProcess (fun t ω => pinned B t ω) P := by
  exact hB.isGaussianProcess.of_isGaussianProcess fun t =>
    ⟨{t, 1},
      { toFun := fun x => x ⟨t, by simp⟩ - (t : ℝ) * x ⟨1, by simp⟩
        map_add' := by intro x y; simp only [Pi.add_apply]; ring
        map_smul' := by intro c x; simp [Pi.smul_apply, RingHom.id_apply]; ring },
      by intro ω; rfl⟩

def pinnedJoint {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) :
    Sum (↥(Set.Icc (0 : ℝ≥0) 1)) Unit → Ω → ℝ :=
  Sum.elim (fun t ω => pinned B t.1 ω) (fun _ ω => B 1 ω)
theorem pinnedJoint_gaussianProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    IsGaussianProcess (pinnedJoint B) P := by
  exact hB.isGaussianProcess.of_isGaussianProcess fun z =>
    match z with
    | .inl t =>
        ⟨{t.1, 1},
          { toFun := fun x => x ⟨t.1, by simp⟩ - (t.1 : ℝ) * x ⟨1, by simp⟩
            map_add' := by intro x y; simp only [Pi.add_apply]; ring
            map_smul' := by intro c x; simp [Pi.smul_apply, RingHom.id_apply]; ring },
          by intro ω; rfl⟩
    | .inr _ =>
        ⟨{1},
          { toFun := fun x => x ⟨1, by simp⟩
            map_add' := by intro x y; simp
            map_smul' := by intro c x; simp },
          by intro ω; rfl⟩

theorem pinned_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    IndepFun (fun ω (t : ↥(Set.Icc (0 : ℝ≥0) 1)) => pinned B t.1 ω) (B 1) P := by
  have hJoint := pinnedJoint_gaussianProcess hB
  have hInd := IsGaussianProcess.indepFun_of_covariance_eq_zero
    (X := fun (t : ↥(Set.Icc (0 : ℝ≥0) 1)) (ω : Ω) => pinned B t.1 ω)
    (Y := fun (_ : Unit) (ω : Ω) => B 1 ω) hJoint
    (fun t => by
      change AEMeasurable (fun ω => B t.1 ω - (t.1 : ℝ) * B 1 ω) P
      exact (hB.isGaussianProcess.aemeasurable t.1).sub
        ((hB.isGaussianProcess.aemeasurable 1).const_mul _))
    (fun _ => hB.isGaussianProcess.aemeasurable 1)
    (by
      intro t _
      have hsM : MemLp (B t.1) 2 P :=
        (hB.isGaussianProcess.hasGaussianLaw_eval t.1).memLp_two
      have h1M : MemLp (B 1) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two
      change cov[B t.1 - (fun ω => (t.1 : ℝ) * B 1 ω), B 1; P] = 0
      rw [covariance_sub_left hsM (h1M.const_mul _) h1M, covariance_const_mul_left]
      rw [hB.covariance_eval t.1 1, hB.covariance_eval 1 1]
      simp only [min_eq_left (by exact_mod_cast t.2.2), min_self]
      norm_num)
  have hEval := hInd.comp measurable_id (measurable_pi_apply ())
  simpa [Function.comp_def] using hEval
theorem pinned_restricted_gaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    IsGaussianProcess (fun t : ↥(Set.Icc (0 : ℝ≥0) 1) => fun ω => pinned B t.1 ω) P :=
  (pinned_gaussianProcess hB).comp_right Subtype.val
end Landau.Sharp
