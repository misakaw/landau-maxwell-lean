module
public import Sharp.ScoreBound
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def spread (P : Measure Ω) (μ : Measure (Space d)) (U : Channel d → Ω → ℝ)
    (n : ℕ) (c : Channel d) :=
  (∫ ω, U c ω ^ 2 ∂P) - scaling (regR n) c ^ 2 *
    energy (logMix μ (regR n) (regS n))
      (X c (logMix μ (regR n) (regS n)))

theorem spread_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (Space d)} {Y : Ω → Space d} {U : Channel d → Ω → ℝ}
    (hμ : Standard μ) (hy : MeasurePreserving Y P μ)
    (hu : WeakScores P Y U) (n : ℕ) (c : Channel d) :
    0 ≤ spread P μ U n c := by
  have := hμ.prob
  let r := regR n
  let s := regS n
  let u := logMix μ r s
  have hs : 0 < s := (rescaling_reg n).2.1
  have hX : MemLp (X c u) 2 (law u) := by
    let hp := hμ.prepared_mix r hs
    rcases c with i|⟨i,j⟩
    · exact hp.score i
    · exact hp.spin i j
  have hmean := mean_energy hX
  have hvol := hmean.to_volume (smooth_logMix μ r hs).continuous
  have hmarg := score_marginal hy.measurable (hu c).1 r hs
  have hpoint : ∀ x, mix μ r s x * (scaling r c * X c u x)^2 ≤
      ∫ ω, kernel r s x (Y ω) * U c ω ^ 2 ∂P := by
    intro x
    let k := fun ω => kernel r s x (Y ω)
    have hi : Mean P (mix μ r s x) k := by
      refine (show Mean μ (mix μ r s x) (kernel r s x) from
        ⟨integrable_kernel_right x r μ hs, rfl⟩).preserving hy
    have ha := ((channel_kernel μ c x r hs).preserving hy).value
    have he : (∫ ω, k ω * U c ω ∂P) =
        -(∫ ω, k ω ∂P) * (scaling r c * X c u x) := by
      rw [hi.value]
      refine ((hu c).2 n x).trans (ha.trans ?_)
      ring
    have hq := smooth_square (hu c).1
      ((smooth_kernel_right x r s).continuous.measurable.comp hy.measurable)
      (fun ω => (kernel_pos x (Y ω) r hs).le)
      (fun ω => gauss_bound (x-r • Y ω) hs) he
    simpa [k, hi.value] using hq
  have hlhs : Integrable (fun x => mix μ r s x * (scaling r c * X c u x)^2) volume := by
    have h' := hvol.integrable.const_mul (scaling r c ^ 2)
    refine h'.congr (ae_of_all _ fun x => ?_)
    dsimp [u]
    rw [exp_logMix μ r hs]
    ring
  have hineq := integral_mono hlhs hmarg.integrable (fun x => hpoint x)
  rw [hmarg.value] at hineq
  have heq : (∫ x, mix μ r s x * (scaling r c * X c u x)^2) =
      scaling r c ^ 2 * energy u (X c u) := by
    calc
      _ = ∫ x, scaling r c ^ 2 * (Real.exp (u x) * (X c u x)^2) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp [u]
        rw [exp_logMix μ r hs]
        ring
      _ = scaling r c ^ 2 * ∫ x, Real.exp (u x) * (X c u x)^2 := by rw [integral_const_mul]
      _ = scaling r c ^ 2 * ∫ x, (X c u x)^2 ∂law u := by
        rw [hvol.value, hmean.value]
      _ = scaling r c ^ 2 * energy u (X c u) := by rw [energy_eq]
  unfold spread
  dsimp [r,s,u] at hineq heq ⊢
  rw [← heq]
  linarith

theorem spread_sum {P : Measure Ω} {μ : Measure (Space d)}
    {U : Channel d → Ω → ℝ} (n : ℕ) :
    (∑ c, weights (smoothedCoeff (diffusivity μ) (regR n) (regS n)) (order d) c /
        scaling (regR n) c ^ 2 * spread P μ U n c) =
      scoreCost P (smoothedCoeff (diffusivity μ) (regR n) (regS n)) (regR n) U -
        (smoothedProduction μ (regR n) (regS n) + (d:ℝ)) := by
  let r := regR n
  let s := regS n
  let M := smoothedCoeff (diffusivity μ) r s
  let q := order d
  have henergy : (∑ c, weights M q c * energy (logMix μ r s) (X c (logMix μ r s))) =
      smoothedProduction μ r s + (d:ℝ) := by
    rw [← fisher_by_channels]
    rw [smoothedProduction,production,sub_add_cancel]
  have hscale (c : Channel d) : scaling r c ≠ 0 := by
    cases c with
    | inl i => exact (rescaling_reg n).1.ne'
    | inr ij => norm_num [scaling]
  rw [← henergy,scoreCost,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold spread
  have hp : scaling (regR n) c ≠ 0 := hscale c
  unfold M r s q
  field_simp

end
end Landau.Sharp
