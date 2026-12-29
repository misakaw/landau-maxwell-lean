module
public import Sharp.TriLaw28Bounds
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace TriLaw

theorem characteristic_joint_continuous (μ : Measure Point) (z : Point)
    (hμ : Standard μ) {T : ℝ} {K : Set Point} (hK : IsCompact K) :
    ContinuousOn (fun p : ℝ × Point => characteristic μ z p.2 p.1)
      (Icc (0:ℝ) T ×ˢ K) := by
  let A : Set (ℝ × Point) := Icc (0:ℝ) T ×ˢ K
  have hA : IsCompact A := by dsimp [A]; exact isCompact_Icc.prod hK
  have hf : Continuous (fun p : (ℝ × Point) × Point => wave p.1.2 p.2) := by
    unfold wave HighLaw28.phase
    fun_prop
  apply HighLaw28.tagLaw_parametric_complex_pairing_continuous
    (by norm_num : 2 ≤ 3) μ z hμ A hA (fun p => p.1) (by fun_prop)
    (fun _ hp => hp.1.1) (fun q : (ℝ × Point) × Point => wave q.1.2 q.2) hf 1
  intro p hp x
  have hw : ‖wave p.2 x‖ = 1 := by
    unfold wave
    rw [show Complex.I*(HighLaw28.phase p.2 x:ℂ) =
      (HighLaw28.phase p.2 x:ℂ)*Complex.I by ring]
    simp [Complex.norm_exp_ofReal_mul_I]
  rw [hw]
  nlinarith [r2_nonneg x]

theorem generator_joint_continuous (μ : Measure Point) (z : Point)
    (hμ : Standard μ) {T : ℝ} {K : Set Point} (hK : IsCompact K) :
    ContinuousOn (fun p : ℝ × Point => generator μ z p.2 p.1)
      (Icc (0:ℝ) T ×ˢ K) := by
  let A : Set (ℝ × Point) := Icc (0:ℝ) T ×ˢ K
  have hA : IsCompact A := by dsimp [A]; exact isCompact_Icc.prod hK
  have hkcont : ContinuousOn r2 K := smooth_r2.continuous.continuousOn
  obtain ⟨B,hB⟩ := hK.bddAbove_image hkcont
  let C : ℝ := 5*(1+max 0 B)
  have hpj : Continuous (fun q : (ℝ × Point) × Point =>
      HighLaw28.phase q.1.2 q.2) := by
    unfold HighLaw28.phase
    fun_prop
  have hw : Continuous (fun q : (ℝ × Point) × Point => wave q.1.2 q.2) := by
    unfold wave
    fun_prop
  have hrX : Continuous (fun q : (ℝ × Point) × Point => r2 q.2) :=
    smooth_r2.continuous.comp continuous_snd
  have hrK : Continuous (fun q : (ℝ × Point) × Point => r2 q.1.2) :=
    smooth_r2.continuous.comp continuous_fst.snd
  have ha : Continuous (fun q : (ℝ × Point) × Point =>
      HighLaw28.angularFrequency q.1.2 q.2) := by
    unfold HighLaw28.angularFrequency
    simpa [mul_comm] using ((hrK.mul hrX).sub (hpj.pow 2)).div_const (order 3)
  have hc : Continuous (fun q : (ℝ × Point) × Point =>
      generatorSymbol (prescribed μ q.1.1) q.1.2 q.2) := by
    have hpot : Continuous (fun q : (ℝ × Point) × Point =>
        ∑ i, prescribed μ q.1.1 i*(q.1.2 i)^2) := by fun_prop
    have hpc : Continuous (fun q : (ℝ × Point) × Point =>
        (HighLaw28.phase q.1.2 q.2:ℂ)) := Complex.continuous_ofReal.comp hpj
    have hac : Continuous (fun q : (ℝ × Point) × Point =>
        (HighLaw28.angularFrequency q.1.2 q.2:ℂ)) := Complex.continuous_ofReal.comp ha
    have hpotc : Continuous (fun q : (ℝ × Point) × Point =>
        ((∑ i, prescribed μ q.1.1 i*(q.1.2 i)^2:ℝ):ℂ)) :=
      Complex.continuous_ofReal.comp hpot
    have hconst : Continuous (fun _ : (ℝ × Point) × Point => (2:ℂ)*Complex.I) :=
      continuous_const
    unfold generatorSymbol
    convert ((hpotc.add hac).neg).sub (hconst.mul hpc) using 1
  have hf : Continuous (fun q : (ℝ × Point) × Point =>
      generatorIntegrand (prescribed μ q.1.1) q.1.2 q.2) := by
    change Continuous (fun q : (ℝ × Point) × Point =>
      generatorSymbol (prescribed μ q.1.1) q.1.2 q.2 * wave q.1.2 q.2)
    exact hc.mul hw
  apply HighLaw28.tagLaw_parametric_complex_pairing_continuous
    (by norm_num : 2 ≤ 3) μ z hμ A hA (fun p => p.1) (by fun_prop)
    (fun _ hp => hp.1.1)
    (fun q : (ℝ × Point) × Point => generatorIntegrand (prescribed μ q.1.1) q.1.2 q.2)
    hf C
  intro p hp x
  have hallowed : Allowed (prescribed μ p.1) := hμ.prescribed_allowed
    (by norm_num : 2 ≤ 3) hp.1.1
  have hk : r2 p.2 ≤ B := hB (mem_image_of_mem _ hp.2)
  have hk' : r2 p.2 ≤ max 0 B := hk.trans (le_max_right _ _)
  have hgrowth := generatorIntegrand_growth (prescribed μ p.1) p.2 hallowed x
  dsimp [C]
  exact hgrowth.trans (mul_le_mul_of_nonneg_right
    (by nlinarith [r2_nonneg p.2, hk, hk']) (by positivity [r2_nonneg x]))

end TriLaw
end
end Landau.Sharp
