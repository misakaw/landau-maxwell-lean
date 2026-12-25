module
public import Sharp.Scores
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → Space d} {S : Ω → ℝ} {r s : ℝ}

variable {U : Channel d → Ω → ℝ}

def scoreCost (P : Measure Ω) (M : Fin d → ℝ) (r : ℝ) (U : Channel d → Ω → ℝ) : ℝ :=
  ∑ c, weights M (order d) c / scaling r c ^ 2 * ∫ ω, U c ω ^ 2 ∂P

theorem score_smooth_bound (hd : 2 ≤ d) (hμ : Standard μ)
    (hy : MeasurePreserving Y P μ) (hu : WeakScores P Y U) (n : ℕ) :
    smoothedProduction μ (regR n) (regS n) + d ≤
      scoreCost P (smoothedCoeff (diffusivity μ) (regR n) (regS n)) (regR n) U := by
  have := hμ.prob
  let r := regR n
  let s := regS n
  let M := smoothedCoeff (diffusivity μ) r s
  let W := weights M (order d)
  have hr : 0 < r := (rescaling_reg n).1
  have hs : 0 < s := (rescaling_reg n).2.1
  have hp (c : Channel d) : 0 ≤ W c := by
    rcases c with i|⟨i,j⟩
    · exact add_nonneg (mul_nonneg (sq_nonneg _) (hμ.diffusivity_nonneg hd i)) hs.le
    exact div_nonneg zero_le_one (mul_nonneg (by norm_num) (order_pos hd).le)
  have hm := (hμ.prepared_mix r hs).mean_localEnergy M (order d)
  have hb := Mean.univ fun c =>
    (score_marginal hy.measurable (hu c).1 r hs).scale (W c / scaling r c ^ 2)
  rw [smoothedProduction,production,sub_add_cancel]
  refine (hm.value.symm.trans_le (integral_mono hm.integrable hb.integrable ?_)).trans_eq hb.value
  intro x
  rw [localEnergy,exp_logMix μ r hs,gamma,carré,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  let k (ω : Ω) := kernel r s x (Y ω)
  have hi : Mean P (mix μ r s x) k :=
    (show Mean μ (mix μ r s x) (kernel r s x) from
      ⟨integrable_kernel_right x r μ hs,rfl⟩).preserving hy
  have ha := ((channel_kernel μ c x r hs).preserving hy).value
  have he : (∫ ω, k ω * U c ω ∂P) =
      -(∫ ω, k ω ∂P) * (scaling r c * X c (logMix μ r s) x) := by
    rw [hi.value]
    refine ((hu c).2 n x).trans (ha.trans ?_)
    ring
  have hq := smooth_square (hu c).1
    ((smooth_kernel_right x r s).continuous.measurable.comp hy.measurable)
    (fun ω => (kernel_pos x (Y ω) r hs).le)
    (fun ω => gauss_bound (x-r • Y ω) hs) he
  have hq' : (∫ ω, k ω ∂P) * (scaling r c * X c (logMix μ r s) x)^2 ≤
      ∫ ω, k ω * U c ω^2 ∂P := hq
  rw [hi.value] at hq'
  have hz : 0 < scaling r c := by cases c; exact hr; exact zero_lt_one
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left hq' (div_nonneg (hp c) (sq_nonneg _)))
  change mix μ r s x * (W c * (X c (logMix μ r s) x * X c (logMix μ r s) x)) = _
  field_simp

theorem scoreCost_limit (P : Measure Ω) (M : Fin d → ℝ) (U : Channel d → Ω → ℝ) :
    Tendsto (fun n => scoreCost P (smoothedCoeff M (regR n) (regS n)) (regR n) U)
      atTop (𝓝 (scoreCost P M 1 U)) := by
  unfold scoreCost
  refine tendsto_finsetSum Finset.univ fun c _ => ?_
  rcases c with i|⟨i,j⟩
  · have h := (((tendsto_regR.pow 2).mul_const (M i)).add tendsto_regS).div
      (tendsto_regR.pow 2) (by norm_num)
    simp only [one_pow,one_mul,add_zero] at h
    simp only [weights,scaling,one_pow,smoothedCoeff]
    exact h.mul_const _
  exact tendsto_const_nhds

/-- Comparison with the exact closed production in the original Landau project. -/
theorem score_bound (hd : 2 ≤ d) (hv : MomentFlow ν) (ht : 0 < t)
    (hy : MeasurePreserving Y P (ν t)) (hu : WeakScores P Y U) :
    dissipationAt ν t + (d:ℝ) ≤ scoreCost P (prescribed (ν 0) t) 1 U := by
  have hm := hv.normal t ht.le
  obtain ⟨hf,he,_,hn⟩ := hv.regular (static_estimate hd) ht
  have hl := hf.regProd_limit (he ▸ hm) hd hn
  have hl' : Tendsto (fun n => smoothedProduction (ν t) (regR n) (regS n))
      atTop (𝓝 (dissipationAt ν t)) := by
    refine hl.congr fun n => ?_
    unfold regProd
    exact congrArg (fun ρ => smoothedProduction ρ (regR n) (regS n)) he.symm
  rw [← hv.prescribed_eq ht.le]
  exact le_of_tendsto_of_tendsto' (hl'.add_const (d:ℝ)) (scoreCost_limit P _ U)
    (score_smooth_bound hd hm hy hu)

#print axioms score_bound
#print axioms score_smooth_bound
#print axioms scoreCost_limit
end
end Landau.Sharp
