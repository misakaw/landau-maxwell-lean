module
public import Sharp.TriLaw28Actual
public import Sharp.TriLaw28Euler
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Atom MeasureTheory Set Filter Topology
open scoped Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.style.haveILetI false

namespace TriLaw

private theorem probability_finite {ρ : Measure Point} (hp : IsProbabilityMeasure ρ) :
    IsFiniteMeasure ρ := by
  constructor
  rw [hp.measure_univ]
  exact ENNReal.one_lt_top

/-- A single bound for the actual complex generator on a compact time and
frequency set. It uses only the second moment bound of the linear law. -/
theorem actual_generator_uniform_bound {μ : Measure Point} (hμ : Standard μ)
    (z : Point) {T : ℝ} (hT : 0 ≤ T) {S : Set Point} (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ k ∈ S,
      ‖generator μ z k t‖ ≤ C := by
  by_cases hEmpty : S = ∅
  · refine ⟨0,le_rfl,?_⟩
    intro t ht k hk
    simp [hEmpty] at hk
  · have hNE : S.Nonempty := Set.ne_empty_iff_nonempty.mp hEmpty
    let hl := HighLaw28.tagLaw_linear (by norm_num : 2 ≤ 3) μ z hμ
    obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn
      (smooth_r2.continuous.continuousOn)
    obtain ⟨Cr,hCr⟩ := hl.bounded T hT
    obtain ⟨k0,hk0⟩ := hNE
    have hR0 : 0 ≤ R := by
      have hr := hR k0 hk0
      rw [Real.norm_eq_abs] at hr
      nlinarith [abs_nonneg (r2 k0)]
    have hCr0 : 0 ≤ Cr := by
      have hp0 : IsProbabilityMeasure (tagLaw μ z 1 0) := hl.prob 0 le_rfl
      letI : IsProbabilityMeasure (tagLaw μ z 1 0) := hp0
      letI : IsFiniteMeasure (tagLaw μ z 1 0) := probability_finite hp0
      have hm0 : 0 ≤ ∫ x, r2 x ∂tagLaw μ z 1 0 :=
        integral_nonneg (fun x => r2_nonneg x)
      exact hm0.trans (hCr 0 ⟨le_rfl,hT⟩)
    let C : ℝ := 5*(1+R)*(1+Cr)
    have hC0 : 0 ≤ C := by dsimp [C]; positivity
    refine ⟨C,hC0,?_⟩
    intro t ht k hk
    let ρ := tagLaw μ z 1 t
    have hp : IsProbabilityMeasure ρ := hl.prob t ht.1
    letI : IsProbabilityMeasure ρ := hp
    letI : IsFiniteMeasure ρ := probability_finite hp
    have h2 : SecondMoments ρ := hl.second t ht.1
    have hM : Allowed (prescribed μ t) := hμ.prescribed_allowed
      (by norm_num : 2 ≤ 3) ht.1
    have hgi : Integrable (fun x => generatorIntegrand (prescribed μ t) k x) ρ :=
      generatorIntegrand_integrable ρ h2 (prescribed μ t) k hM
    have hdom : Integrable (fun x : Point =>
        5*(1+r2 k)*(1+r2 x)) ρ := by
      have h1 : Integrable (fun _ : Point => (1:ℝ)) ρ := integrable_const _
      simpa [Pi.add_apply,mul_add] using (h1.add h2.total.integrable).const_mul
        (5*(1+r2 k))
    have hkR : r2 k ≤ R := by
      have hr := hR k hk
      rw [Real.norm_eq_abs] at hr
      exact (le_abs_self _).trans hr
    have htCr : ∫ x, r2 x ∂ρ ≤ Cr := hCr t ht
    have hmoment0 : 0 ≤ ∫ x, r2 x ∂ρ :=
      integral_nonneg (fun x => r2_nonneg x)
    change ‖∫ x, generatorIntegrand (prescribed μ t) k x ∂ρ‖ ≤ C
    calc
      ‖∫ x, generatorIntegrand (prescribed μ t) k x ∂ρ‖ ≤
          ∫ x, ‖generatorIntegrand (prescribed μ t) k x‖ ∂ρ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, 5*(1+r2 k)*(1+r2 x) ∂ρ :=
        integral_mono_ae hgi.norm hdom (ae_of_all _ fun x =>
          generatorIntegrand_growth (prescribed μ t) k hM x)
      _ = 5*(1+r2 k)*(1+∫ x, r2 x ∂ρ) := by
        rw [integral_const_mul, integral_add (integrable_const 1) h2.total.integrable]
        simp [Measure.real_def]
      _ ≤ C := by
        dsimp [C]
        have hk' : 1+r2 k ≤ 1+R := by linarith
        have ht' : 1+∫ x, r2 x ∂ρ ≤ 1+Cr := by linarith
        calc
          5*(1+r2 k)*(1+∫ x, r2 x ∂ρ) ≤ 5*(1+R)*(1+∫ x, r2 x ∂ρ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hk' (by norm_num)) (by linarith)
          _ ≤ 5*(1+R)*(1+Cr) :=
            mul_le_mul_of_nonneg_left ht' (by positivity)

theorem complex_weakEuler_compact_domain {K : Type*} [MetricSpace K]
    {S : Set K} (hS : IsCompact S) {T : ℝ}
    (F G : ℝ → K → ℂ)
    (hG : ContinuousOn (fun p : ℝ × K => G p.1 p.2) (Icc (0:ℝ) T ×ˢ S))
    (hbal : ∀ a b, 0 ≤ a → a ≤ b → ∀ x ∈ S,
      F b x - F a x = ∫ u in a..b, G u x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ a step x, a ∈ Icc (0:ℝ) T → 0 < step → step < η →
      a+step ≤ T → x ∈ S →
        ‖F (a+step) x-F a x-step*G a x‖ ≤ ε*step := by
  let A : Set (ℝ × K) := Icc (0:ℝ) T ×ˢ S
  have hA : IsCompact A := by dsimp [A]; exact isCompact_Icc.prod hS
  have hu := hA.uniformContinuousOn_of_continuous hG
  obtain ⟨η,hη,hclose⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨η,hη,?_⟩
  intro a step x ha hstep hsmall hend hx
  have hline : ContinuousOn (fun u : ℝ => G u x) (Icc (0:ℝ) T) :=
    hG.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun u hu => ⟨hu,hx⟩)
  have hlineInt : IntervalIntegrable (fun u : ℝ => G u x) volume a (a+step) :=
    (hline.mono (Icc_subset_Icc ha.1 hend)).intervalIntegrable_of_Icc
      (by linarith)
  have hconstInt : IntervalIntegrable (fun _ : ℝ => G a x) volume a (a+step) :=
    intervalIntegrable_const
  have hconst : ∫ u in a..a+step, G a x = step*G a x := by
    rw [intervalIntegral.integral_const]
    simp
  have hrepr : F (a+step) x-F a x-step*G a x =
      ∫ u in a..a+step, G u x-G a x := by
    rw [hbal a (a+step) ha.1 (by linarith) x hx, ← hconst,
      ← intervalIntegral.integral_sub hlineInt hconstInt]
  have hpoint : ∀ u ∈ uIoc a (a+step), ‖G u x-G a x‖ ≤ ε := by
    intro u hu'
    rw [uIoc_of_le (by linarith : a ≤ a+step)] at hu'
    have hu0 : u ∈ Icc (0:ℝ) T :=
      ⟨ha.1.trans (le_of_lt hu'.1),hu'.2.trans hend⟩
    have haA : (a,x) ∈ A := ⟨ha,hx⟩
    have huA : (u,x) ∈ A := ⟨hu0,hx⟩
    have hdist : dist (u,x) (a,x) < η := by
      rw [Prod.dist_eq,Real.dist_eq,dist_self,max_eq_left (abs_nonneg (u-a)),
        abs_of_nonneg (sub_nonneg.mpr (le_of_lt hu'.1))]
      linarith [hu'.2,hsmall]
    have hc := hclose (u,x) huA (a,x) haA hdist
    simpa only [dist_eq_norm] using hc.le
  have hIntBound := intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=ε) hpoint
  calc
    ‖F (a+step) x-F a x-step*G a x‖ =
        ‖∫ u in a..a+step, G u x-G a x‖ := by rw [hrepr]
    _ ≤ ε*|(a+step)-a| := hIntBound
    _ = ε*step := by rw [show (a+step)-a=step by ring,abs_of_pos hstep]

/-- The actual tagged characteristic has a uniform first order Euler
remainder on every compact frequency set, including the initial time. -/
theorem actual_euler_uniform {μ : Measure Point} (hμ : Standard μ) (z : Point)
    {T : ℝ} {S : Set Point} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ t step k, t ∈ Icc (0:ℝ) T → 0 < step → step < η →
      t+step ≤ T → k ∈ S →
        ‖characteristic μ z k (t+step) - characteristic μ z k t -
          step*generator μ z k t‖ ≤ ε*step := by
  have hG := generator_joint_continuous μ z hμ (T:=T) (K:=S) hS
  exact complex_weakEuler_compact_domain hS (T:=T)
    (fun t k => characteristic μ z k t) (fun t k => generator μ z k t)
    hG (fun a b ha hab k hk => characteristic_interval μ z k hμ ha hab) hε

end TriLaw
end
end Landau.Sharp
