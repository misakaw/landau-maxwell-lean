module
public import Sharp.TriLaw28Formula
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace TriLaw

theorem phase_abs_bound (k x : Point) :
    |HighLaw28.phase k x| ≤ 1 + r2 k * r2 x := by
  have hsq := HighLaw28.phase_sq_bound k x
  have hprod : 0 ≤ r2 k * r2 x := mul_nonneg (r2_nonneg k) (r2_nonneg x)
  have habs : |HighLaw28.phase k x|^2 ≤ r2 k * r2 x := by
    simpa [sq_abs] using hsq
  nlinarith [sq_nonneg (|HighLaw28.phase k x| - (1 + r2 k*r2 x))]

theorem potential_bound (M k : Point) (hM : Allowed M) :
    0 ≤ ∑ i, M i*(k i)^2 ∧ ∑ i, M i*(k i)^2 ≤ 3*r2 k := by
  have hki (i : Fin 3) : (k i)^2 ≤ r2 k := by
    unfold r2
    exact Finset.single_le_sum (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i)
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hM.nonneg i) (sq_nonneg _)
  · calc
      ∑ i, M i*(k i)^2 ≤ ∑ i, M i*r2 k :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hki i) (hM.nonneg i)
      _ = (∑ i, M i)*r2 k := by rw [← Finset.sum_mul]
      _ = 3*r2 k := by rw [hM.trace]; norm_num

theorem generatorIntegrand_growth (M k : Point) (hM : Allowed M) (x : Point) :
    ‖generatorIntegrand M k x‖ ≤ 5*(1+r2 k)*(1+r2 x) := by
  have hq := r2_nonneg k
  have hx := r2_nonneg x
  obtain ⟨hp0,hp⟩ := potential_bound M k hM
  have hω0 := HighLaw28.angularFrequency_nonneg (by norm_num : 2 ≤ 3) k x
  have hω' := HighLaw28.angularFrequency_le (by norm_num : 2 ≤ 3) k x
  have horder : order 3 = 2 := by norm_num [order]
  rw [horder] at hω'
  have hphase := phase_abs_bound k x
  have hcoef : ‖generatorSymbol M k x‖ ≤
      (3*r2 k + (r2 k*r2 x)/2) + 2*(1+r2 k*r2 x) := by
    unfold generatorSymbol
    have hfirst : ‖Complex.ofReal (∑ i, M i*(k i)^2 +
        HighLaw28.angularFrequency k x)‖ =
        ∑ i, M i*(k i)^2 + HighLaw28.angularFrequency k x := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg hp0 hω0)]
    have hsecond : ‖(2:ℂ)*Complex.I*Complex.ofReal (HighLaw28.phase k x)‖ =
        2*|HighLaw28.phase k x| := by
      simp [Complex.norm_real, Real.norm_eq_abs]
    have htriangle :
        ‖-(Complex.ofReal (∑ i, M i*(k i)^2) +
          Complex.ofReal (HighLaw28.angularFrequency k x)) -
          2*Complex.I*Complex.ofReal (HighLaw28.phase k x)‖ ≤
        ‖Complex.ofReal (∑ i, M i*(k i)^2) +
          Complex.ofReal (HighLaw28.angularFrequency k x)‖ +
          ‖2*Complex.I*Complex.ofReal (HighLaw28.phase k x)‖ := by
      calc
        ‖-(Complex.ofReal (∑ i, M i*(k i)^2) +
            Complex.ofReal (HighLaw28.angularFrequency k x)) -
            2*Complex.I*Complex.ofReal (HighLaw28.phase k x)‖ ≤
            ‖-(Complex.ofReal (∑ i, M i*(k i)^2) +
              Complex.ofReal (HighLaw28.angularFrequency k x))‖ +
              ‖2*Complex.I*Complex.ofReal (HighLaw28.phase k x)‖ := norm_sub_le _ _
        _ = _ := by rw [norm_neg]
    calc
      ‖generatorSymbol M k x‖ ≤
          ‖Complex.ofReal (∑ i, M i*(k i)^2 + HighLaw28.angularFrequency k x)‖ +
            ‖2*Complex.I*Complex.ofReal (HighLaw28.phase k x)‖ := by
        simpa only [generatorSymbol, ← Complex.ofReal_add] using htriangle
      _ = (∑ i, M i*(k i)^2 + HighLaw28.angularFrequency k x) +
            2*|HighLaw28.phase k x| := by
          rw [hfirst, hsecond]
      _ ≤ (3*r2 k + (r2 k*r2 x)/2) + 2*(1+r2 k*r2 x) := by
          have hω'' : HighLaw28.angularFrequency k x ≤ r2 k*r2 x/2 := by
            simpa [horder] using hω'
          nlinarith [hp,hω'',hphase]
  have hwave : ‖wave k x‖ = 1 := by
    unfold wave
    rw [show Complex.I*(HighLaw28.phase k x : ℂ) =
      (HighLaw28.phase k x : ℂ)*Complex.I by ring]
    simp [Complex.norm_exp_ofReal_mul_I]
  calc
    ‖generatorIntegrand M k x‖ = ‖generatorSymbol M k x‖ * ‖wave k x‖ := norm_mul _ _
    _ = ‖generatorSymbol M k x‖ := by rw [hwave, mul_one]
    _ ≤ (3*r2 k + (r2 k*r2 x)/2) + 2*(1+r2 k*r2 x) := hcoef
    _ ≤ 5*(1+r2 k)*(1+r2 x) := by nlinarith [mul_nonneg hq hx]

theorem backward_cosine_growth (M k : Point) (hM : Allowed M) (x : Point) :
    |Landau.Velocity.backward M (HighLaw28.cosineWave k) x| ≤
      5*(1+r2 k)*(1+r2 x) := by
  calc
    |Landau.Velocity.backward M (HighLaw28.cosineWave k) x| =
        |(generatorIntegrand M k x).re| := by
          have hs := generatorIntegrand_split M k x
          simp [hs]
    _ ≤ ‖generatorIntegrand M k x‖ := Complex.abs_re_le_norm _
    _ ≤ 5*(1+r2 k)*(1+r2 x) := generatorIntegrand_growth M k hM x

theorem backward_sine_growth (M k : Point) (hM : Allowed M) (x : Point) :
    |Landau.Velocity.backward M (HighLaw28.sineWave k) x| ≤
      5*(1+r2 k)*(1+r2 x) := by
  calc
    |Landau.Velocity.backward M (HighLaw28.sineWave k) x| =
        |(generatorIntegrand M k x).im| := by
          have hs := generatorIntegrand_split M k x
          simp [hs]
    _ ≤ ‖generatorIntegrand M k x‖ := Complex.abs_im_le_norm _
    _ ≤ 5*(1+r2 k)*(1+r2 x) := generatorIntegrand_growth M k hM x

theorem generatorIntegrand_integrable
    (ρ : Measure Point) [IsProbabilityMeasure ρ] (hρ : SecondMoments ρ)
    (M k : Point) (hM : Allowed M) : Integrable (fun x => generatorIntegrand M k x) ρ := by
  have hcont : Continuous (generatorIntegrand M k) := generatorIntegrand_continuous M k
  have hdom : Integrable (fun x : Point => 5*(1+r2 k)*(1+r2 x)) ρ := by
    have h1 : Integrable (fun _ : Point => (1:ℝ)) ρ := integrable_const _
    simpa [Pi.add_apply,mul_add] using (h1.add hρ.total.integrable).const_mul (5*(1+r2 k))
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    exact generatorIntegrand_growth M k hM x

end TriLaw
end
end Landau.Sharp
