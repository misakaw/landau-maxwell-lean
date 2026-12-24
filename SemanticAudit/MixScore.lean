module

public import Landau.Paper

@[expose] public section

namespace Landau.Velocity.ArticleFlow
open MeasureTheory Set
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {d : ℕ} {μ : Measure (Space d)} [IsProbabilityMeasure μ]

def scoreEnvelopeMass (r : ℝ) (p : Space d → ℝ) :=
  (1 + r^2 * (∑ i, diagonal μ i)) * (∫ z, p z) +
    2*r * ∑ i, firstMoment μ i * (∫ z, z i * p z) +
    ∑ i, ∫ z, z i * (z i * p z)

theorem mean_average_weighted_general (h : SecondMoments μ) (r : ℝ)
    {p : Space d → ℝ} (hp : GaussTerm p) :
    Mean volume (scoreEnvelopeMass (μ := μ) r p)
      (fun x => momentWeight x * average μ r p x) := by
  have hm : Mean volume (∫ z, p z) p := ⟨hp.integrable,rfl⟩
  have h₁ (i : Fin d) : Mean volume (∫ z, z i * p z) (fun z => z i * p z) :=
    ⟨(hp.coord i).integrable,rfl⟩
  have h₂ (i : Fin d) : Mean volume (∫ z, z i*(z i*p z)) (fun z => z i*(z i*p z)) :=
    ⟨((hp.coord i).coord i).integrable,rfl⟩
  have he := (Mean.const (μ := μ) 1).shift hm r
  have hb := (h.total.shift hm r).scale (r^2)
  have hc := (Mean.univ fun i => (h.mean_coord i).shift (h₁ i) r).scale (2*r)
  have hz := Mean.univ fun i => (Mean.const (μ := μ) 1).shift (h₂ i) r
  have H := (((he.add hb).add hc).add hz)
  have hv : Mean (μ.prod volume) (scoreEnvelopeMass (μ := μ) r p)
      (fun q => momentWeight q.2*p (q.2-r • q.1)) := by
    refine (H.change_value ?_).congr ?_
    · simp only [scoreEnvelopeMass, one_mul]
      ring
    · rintro ⟨y,x⟩
      simp only [momentWeight,r2,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,one_mul,add_mul,
        Finset.sum_mul,Finset.mul_sum,add_assoc]
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
  refine hv.marginal.congr fun x => ?_
  change (∫ y, momentWeight x*p (x-r • y) ∂μ) = _
  rw [integral_const_mul]
  rfl

theorem mix_score (h : SecondMoments μ) (r : ℝ) {s : ℝ} (hs : 0 < s) :
    (∀ i, MemLp (D i (logMix μ r s)) 2 (law (logMix μ r s))) ∧
      ∀ i j, MemLp (rot i j (logMix μ r s)) 2 (law (logMix μ r s)) := by
  have hbase (i : Fin d) :
      Integrable (fun x => momentWeight x *
        (mix μ r s x * (D i (logMix μ r s) x)^2)) := by
    let p := noisyPower (normalScore s i) s 2
    have hp : GaussTerm p := (score_polynomial i s).noisy hs 2
    have he := mean_average_weighted_general h r hp
    have hpoint (x : Space d) :
        mix μ r s x * (D i (logMix μ r s) x)^2 ≤ average μ r p x := by
      dsimp [p]
      exact (score_conditional i μ r hs).square x (score_polynomial i s) hs
    refine he.integrable.mono'
      ((continuous_const.add smooth_r2.continuous).mul
        ((smooth_mix r μ hs).continuous.mul
          ((smooth_D i (smooth_logMix μ r hs)).continuous.pow 2))).aestronglyMeasurable ?_
    filter_upwards with x
    have hw : 0 ≤ momentWeight x := by unfold momentWeight; linarith [r2_nonneg x]
    calc
      ‖momentWeight x * (mix μ r s x * (D i (logMix μ r s) x)^2)‖ =
          momentWeight x * (mix μ r s x * (D i (logMix μ r s) x)^2) :=
        Real.norm_of_nonneg (mul_nonneg hw (mul_nonneg (mix_pos x r μ hs).le (sq_nonneg _)))
      _ ≤ momentWeight x * average μ r p x := mul_le_mul_of_nonneg_left (hpoint x) hw
  constructor
  · intro i
    rw [memLp_two_iff_integrable_sq
      ((smooth_D i (smooth_logMix μ r hs)).continuous.aestronglyMeasurable),
      law_integrable (smooth_logMix μ r hs)]
    simp_rw [exp_logMix μ r hs]
    have hw := hbase i
    refine hw.mono'
      ((smooth_mix r μ hs).continuous.mul
        ((smooth_D i (smooth_logMix μ r hs)).continuous.pow 2)).aestronglyMeasurable ?_
    filter_upwards with x
    have hweight : 1 ≤ momentWeight x := by unfold momentWeight; linarith [r2_nonneg x]
    have hnon : 0 ≤ mix μ r s x * (D i (logMix μ r s) x)^2 :=
      mul_nonneg (mix_pos x r μ hs).le (sq_nonneg _)
    calc
      ‖mix μ r s x * (D i (logMix μ r s) x)^2‖ =
          mix μ r s x * (D i (logMix μ r s) x)^2 := Real.norm_of_nonneg hnon
      _ ≤ momentWeight x * (mix μ r s x * (D i (logMix μ r s) x)^2) :=
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hweight hnon)
  · intro i j
    rw [memLp_two_iff_integrable_sq
      ((smooth_rot i j (smooth_logMix μ r hs)).continuous.aestronglyMeasurable),
      law_integrable (smooth_logMix μ r hs)]
    simp_rw [exp_logMix μ r hs]
    have hrot : Integrable
        (fun x => mix μ r s x * (rot i j (logMix μ r s) x)^2) := by
      have hmaj := (hbase j).add (hbase i) |>.const_mul 2
      refine hmaj.mono'
        ((smooth_mix r μ hs).continuous.mul
          ((smooth_rot i j (smooth_logMix μ r hs)).continuous.pow 2)).aestronglyMeasurable ?_
      filter_upwards with x
      have hmix := (mix_pos x r μ hs).le
      have hwi : (x i)^2 ≤ momentWeight x := by
        unfold momentWeight
        have hcoord : (x i)^2 ≤ r2 x := by
          unfold r2
          exact Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ i)
        linarith [hcoord]
      have hwj : (x j)^2 ≤ momentWeight x := by
        unfold momentWeight
        have hcoord : (x j)^2 ≤ r2 x := by
          unfold r2
          exact Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ j)
        linarith [hcoord]
      have hfirst : mix μ r s x * (x i * D j (logMix μ r s) x)^2 ≤
          momentWeight x * (mix μ r s x * (D j (logMix μ r s) x)^2) := by
        calc
          _ = mix μ r s x * ((x i)^2 * (D j (logMix μ r s) x)^2) := by rw [mul_pow]
          _ ≤ mix μ r s x * (momentWeight x * (D j (logMix μ r s) x)^2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hwi (sq_nonneg _)) hmix
          _ = _ := by ring
      have hsecond : mix μ r s x * (x j * D i (logMix μ r s) x)^2 ≤
          momentWeight x * (mix μ r s x * (D i (logMix μ r s) x)^2) := by
        calc
          _ = mix μ r s x * ((x j)^2 * (D i (logMix μ r s) x)^2) := by rw [mul_pow]
          _ ≤ mix μ r s x * (momentWeight x * (D i (logMix μ r s) x)^2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hwj (sq_nonneg _)) hmix
          _ = _ := by ring
      have hdiff :
          (x i * D j (logMix μ r s) x - x j * D i (logMix μ r s) x)^2 ≤
            2 * ((x i * D j (logMix μ r s) x)^2 +
              (x j * D i (logMix μ r s) x)^2) := by
        nlinarith [sq_nonneg
          (x i * D j (logMix μ r s) x + x j * D i (logMix μ r s) x)]
      calc
        ‖mix μ r s x * (rot i j (logMix μ r s) x)^2‖ =
            mix μ r s x * (rot i j (logMix μ r s) x)^2 :=
          Real.norm_of_nonneg (mul_nonneg hmix (sq_nonneg _))
        _ ≤ mix μ r s x * (2 * ((x i * D j (logMix μ r s) x)^2 +
            (x j * D i (logMix μ r s) x)^2)) := by
          change mix μ r s x *
              (x i * D j (logMix μ r s) x - x j * D i (logMix μ r s) x)^2 ≤ _
          exact mul_le_mul_of_nonneg_left hdiff hmix
        _ = 2 * (mix μ r s x * (x i * D j (logMix μ r s) x)^2 +
            mix μ r s x * (x j * D i (logMix μ r s) x)^2) := by ring
        _ ≤ 2 * (momentWeight x * (mix μ r s x * (D j (logMix μ r s) x)^2) +
            momentWeight x * (mix μ r s x * (D i (logMix μ r s) x)^2)) := by
          nlinarith [hfirst, hsecond]
    simpa using hrot

end
end Landau.Velocity.ArticleFlow
