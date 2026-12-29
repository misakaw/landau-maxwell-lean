module
public import Sharp.BrownianEnergy
public import Mathlib.Probability.Distributions.Gaussian.Fernique
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem gaussian_square_exp_integrable :
    ∃ C : ℝ, 0 < C ∧ Integrable (fun x : ℝ => Real.exp (C*x^2)) (gaussianReal 0 1) := by
  obtain ⟨C,hC,hI⟩ := IsGaussian.exists_integrable_exp_sq (gaussianReal 0 1)
  refine ⟨C,hC,?_⟩
  simpa [Real.norm_eq_abs, sq_abs] using hI

theorem pin_energy_one_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (z : ℝ) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun ω => Real.exp (a*pinEnergy (realPin B) z 0 ω)) P := by
  obtain ⟨C,hC,hGauss⟩ := gaussian_square_exp_integrable
  let θ : ℝ := min (C/4) 1
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθC : θ ≤ C/4 := min_le_left _ _
  have hscale : 2*θ*(1/3) ≤ C := by nlinarith
  have hbase : Integrable (fun x : ℝ => Real.exp (C*x^2)) (gaussianReal 0 1) := hGauss
  let K : ℝ := 1 + Real.exp (8*θ*(1/3)*z^2) * ∫ x : ℝ, Real.exp (C*x^2) ∂gaussianReal 0 1
  have hK : 0 ≤ K := by
    dsimp [K]
    have hi : 0 ≤ ∫ x : ℝ, Real.exp (C*x^2) ∂gaussianReal 0 1 :=
      integral_nonneg (fun x => (Real.exp_pos _).le)
    positivity
  let Y := pinCoeff (realPin B)
  have hY : NormalCoeffs Y P := brownian_normals hB
  let S : ℝ := 1/3
  have hsumScale : HasSum bridgeScale S := by simpa [S] using scale_sum
  have hSpos : 0 < S := by norm_num [S]
  have hpoint (n : ℕ) (x : ℝ) :
      Real.exp (θ*S*(x+sineShift z 0 n)^2) ≤
        Real.exp (8*θ*S*z^2) * Real.exp (C*x^2) := by
    have hsquare : (sineShift z 0 n)^2 ≤ 4*z^2 := by
      by_cases hn : Odd (n+1) <;> simp [sineShift,hn] <;> nlinarith
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : (x+sineShift z 0 n)^2 ≤ 2*x^2+2*(sineShift z 0 n)^2 := by
      nlinarith [sq_nonneg (x-sineShift z 0 n)]
    have hθS : 0 ≤ θ*S := mul_nonneg hθ.le hSpos.le
    calc
      θ*S*(x+sineShift z 0 n)^2 ≤ θ*S*(2*x^2+2*(sineShift z 0 n)^2) :=
        mul_le_mul_of_nonneg_left hsq hθS
      _ ≤ 8*θ*S*z^2+C*x^2 := by
        have hcoeff : 2*θ*S ≤ C := by simpa [S] using hscale
        calc
          θ*S*(2*x^2+2*(sineShift z 0 n)^2) =
              (2*θ*S)*x^2 + (2*θ*S)*(sineShift z 0 n)^2 := by ring
          _ ≤ C*x^2 + (2*θ*S)*(4*z^2) := by
                exact add_le_add
                  (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg x))
                  (mul_le_mul_of_nonneg_left hsquare (by positivity))
          _ = 8*θ*S*z^2+C*x^2 := by ring
  have hshiftInt (n : ℕ) :
      Integrable (fun x : ℝ => Real.exp (θ*S*(x+sineShift z 0 n)^2)) (gaussianReal 0 1) := by
    exact (hbase.const_mul (Real.exp (8*θ*S*z^2))).mono'
      (by fun_prop) (by
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hpoint n x)
  have hmodeInt (n : ℕ) :
      Integrable (fun ω => Real.exp (θ*S*(Y n ω+sineShift z 0 n)^2)) P := by
    have hmap := coeff_law hY n
    have hm : Measurable (fun x : ℝ => Real.exp (θ*S*(x+sineShift z 0 n)^2)) := by fun_prop
    change Integrable ((fun x : ℝ => Real.exp (θ*S*(x+sineShift z 0 n)^2)) ∘ Y n) P
    have hmapInt : Integrable (fun x : ℝ => Real.exp (θ*S*(x+sineShift z 0 n)^2))
        (Measure.map (Y n) P) := by rw [hmap.2]; exact hshiftInt n
    exact (integrable_map_measure hm.aestronglyMeasurable hmap.1).mp hmapInt
  have hmodeBound (n : ℕ) :
      (∫ ω, Real.exp (θ*S*(Y n ω+sineShift z 0 n)^2) ∂P) ≤ K := by
    have hmap := coeff_law hY n
    have hm : Measurable (fun x : ℝ => Real.exp (θ*S*(x+sineShift z 0 n)^2)) := by fun_prop
    rw [← integral_map hmap.1 hm.aestronglyMeasurable, hmap.2]
    calc
      (∫ x : ℝ, Real.exp (θ*S*(x+sineShift z 0 n)^2) ∂gaussianReal 0 1) ≤
          ∫ x : ℝ, Real.exp (8*θ*S*z^2) * Real.exp (C*x^2) ∂gaussianReal 0 1 := by
            exact integral_mono (hshiftInt n) (hbase.const_mul (Real.exp (8*θ*S*z^2)))
              (hpoint n)
      _ = Real.exp (8*θ*S*z^2) * ∫ x : ℝ, Real.exp (C*x^2) ∂gaussianReal 0 1 := by
            simp only [integral_const_mul]
      _ ≤ K := by
        dsimp [K]
        exact le_add_of_nonneg_left zero_le_one
  let partialSum (N : ℕ) (ω : Ω) := ∑ n ∈ Finset.range N, modePower z 0 n (Y n ω)
  have hpartialIB (N : ℕ) : Integrable (fun ω => Real.exp (θ*partialSum N ω)) P ∧
      (∫ ω, Real.exp (θ*partialSum N ω) ∂P) ≤ K := by
    by_cases hN : N = 0
    · subst N
      constructor
      · simp [partialSum]
      · simp only [partialSum, Finset.sum_range_zero, mul_zero, Real.exp_zero, integral_const]
        dsimp [K]
        have hnonneg : 0 ≤ Real.exp (8*θ*(1/3)*z^2) *
            ∫ x : ℝ, Real.exp (C*x^2) ∂gaussianReal 0 1 := by positivity
        simpa using add_le_add_left hnonneg 1
    · have hSN : 0 < ∑ n ∈ Finset.range N, bridgeScale n := by
        apply Finset.sum_pos
        · intro n hn
          unfold bridgeScale
          positivity
        · exact ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hN)⟩
      let SN : ℝ := ∑ n ∈ Finset.range N, bridgeScale n
      have hSNpos : 0 < SN := by simpa [SN] using hSN
      have hSNleS : SN ≤ S := by
        dsimp [SN]
        calc
          (∑ n ∈ Finset.range N, bridgeScale n) ≤ ∑' n, bridgeScale n :=
            hsumScale.summable.sum_le_tsum (Finset.range N) (fun n hn => scales_bridge.nonneg n)
          _ = S := hsumScale.tsum_eq
      have hmodeSN (n : ℕ) :
          Integrable (fun ω => Real.exp (θ*SN*(Y n ω+sineShift z 0 n)^2)) P := by
        have hmap := coeff_law hY n
        have hm : Measurable (fun x : ℝ => Real.exp (θ*SN*(x+sineShift z 0 n)^2)) := by fun_prop
        apply (hmodeInt n).mono' (hm.comp_aemeasurable hmap.1).aestronglyMeasurable
        filter_upwards with ω
        change |Real.exp (θ*SN*(Y n ω+sineShift z 0 n)^2)| ≤ _
        rw [abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hSNleS hθ.le) (sq_nonneg _)
      have hmodeSNBound (n : ℕ) :
          (∫ ω, Real.exp (θ*SN*(Y n ω+sineShift z 0 n)^2) ∂P) ≤ K := by
        calc
          (∫ ω, Real.exp (θ*SN*(Y n ω+sineShift z 0 n)^2) ∂P) ≤
              ∫ ω, Real.exp (θ*S*(Y n ω+sineShift z 0 n)^2) ∂P := by
                apply integral_mono (hmodeSN n) (hmodeInt n)
                intro ω
                apply Real.exp_le_exp.mpr
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hSNleS hθ.le) (sq_nonneg _)
          _ ≤ K := hmodeBound n
      have hJ : ∀ ω, Real.exp (θ*partialSum N ω) ≤
          ∑ n ∈ Finset.range N, (bridgeScale n/SN) *
            Real.exp (θ*SN*(Y n ω+sineShift z 0 n)^2) := by
        intro ω
        have hsumw : (∑ n ∈ Finset.range N, bridgeScale n/SN) = 1 := by
          dsimp [SN]
          rw [← Finset.sum_div, div_self (ne_of_gt hSNpos)]
        have hj := convexOn_exp.map_sum_le
          (t := Finset.range N) (w := fun n => bridgeScale n/SN)
          (p := fun n => θ*SN*(Y n ω+sineShift z 0 n)^2)
          (fun n hn => div_nonneg (scales_bridge.nonneg n) hSNpos.le) hsumw
          (fun n hn => Set.mem_univ _)
        simp only [smul_eq_mul] at hj
        have hleft : (∑ n ∈ Finset.range N,
            bridgeScale n/SN * (θ*SN*(Y n ω+sineShift z 0 n)^2)) = θ*partialSum N ω := by
          dsimp [partialSum, modePower]
          calc
            (∑ n ∈ Finset.range N,
                bridgeScale n/SN * (θ*SN*(Y n ω+sineShift z 0 n)^2)) =
                ∑ n ∈ Finset.range N, θ*(bridgeScale n*(Y n ω+sineShift z 0 n)^2) := by
                  apply Finset.sum_congr rfl
                  intro n hn
                  field_simp [ne_of_gt hSNpos]
            _ = θ * ∑ n ∈ Finset.range N,
                bridgeScale n*(Y n ω+sineShift z 0 n)^2 := by rw [Finset.mul_sum]
        rw [hleft] at hj
        exact hj
      have hRhs : Integrable (fun ω =>
          ∑ n ∈ Finset.range N, (bridgeScale n/SN) *
            Real.exp (θ*SN*(Y n ω+sineShift z 0 n)^2)) P := by
        apply integrable_finsetSum
        intro n hn
        have hh := (hmodeSN n).const_mul (bridgeScale n/SN)
        convert hh using 1
      have hmPart : AEMeasurable (fun ω => Real.exp (θ*partialSum N ω)) P := by
        have hm : Measurable (fun v : Fin N → ℝ => Real.exp (θ *
            ∑ i : Fin N, modePower z 0 i.val (v i))) := by
          unfold modePower
          fun_prop
        have hc := hm.comp_aemeasurable (hY.measurable N)
        convert hc using 1
        · funext ω
          change Real.exp (θ * partialSum N ω) = Real.exp (θ *
            ∑ i : Fin N, modePower z 0 i.val (coeffVector Y N ω i))
          congr 1
          dsimp [partialSum, coeffVector]
          rw [← Fin.sum_univ_eq_sum_range
            (fun n => modePower z 0 n (Y n ω))]
      have hleft : Integrable (fun ω => Real.exp (θ*partialSum N ω)) P :=
        hRhs.mono' hmPart.aestronglyMeasurable (by
          filter_upwards with ω
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact hJ ω)
      have hbound : (∫ ω, Real.exp (θ*partialSum N ω) ∂P) ≤ K := by
        calc
          (∫ ω, Real.exp (θ*partialSum N ω) ∂P) ≤
              ∫ ω, ∑ n ∈ Finset.range N, bridgeScale n/SN *
                Real.exp (θ*SN*(Y n ω+sineShift z 0 n)^2) ∂P := by
                  exact integral_mono hleft hRhs hJ
          _ = ∑ n ∈ Finset.range N, bridgeScale n/SN *
                ∫ ω, Real.exp (θ*SN*(Y n ω+sineShift z 0 n)^2) ∂P := by
                  rw [integral_finsetSum]
                  · apply Finset.sum_congr rfl
                    intro n hn
                    rw [integral_const_mul]
                  · intro n hn
                    have hh := (hmodeSN n).const_mul (bridgeScale n/SN)
                    convert hh using 1
          _ ≤ ∑ n ∈ Finset.range N, bridgeScale n/SN * K := by
                apply Finset.sum_le_sum
                intro n hn
                exact mul_le_mul_of_nonneg_left (hmodeSNBound n)
                  (div_nonneg (scales_bridge.nonneg n) hSNpos.le)
          _ = K := by
                rw [← Finset.sum_mul, show (∑ n ∈ Finset.range N, bridgeScale n/SN) = 1 from by
                  dsimp [SN]
                  rw [← Finset.sum_div, div_self (ne_of_gt hSNpos)] ]
                ring
      exact ⟨hleft,hbound⟩
  have hHasSum := brownian_energy_series hB z 0
  let fN : ℕ → Ω → ℝ≥0∞ := fun N ω => ENNReal.ofReal (Real.exp (θ*partialSum N ω))
  have hfmeas : ∀ N, AEMeasurable (fN N) P := by
    intro N
    have hm : Measurable (fun v : Fin N → ℝ => ENNReal.ofReal (Real.exp (θ *
        ∑ i : Fin N, modePower z 0 i.val (v i)))) := by
      unfold modePower
      fun_prop
    have hc := hm.comp_aemeasurable (hY.measurable N)
    convert hc using 1
    · funext ω
      change ENNReal.ofReal (Real.exp (θ * partialSum N ω)) = ENNReal.ofReal
        (Real.exp (θ * ∑ i : Fin N, modePower z 0 i.val (coeffVector Y N ω i)))
      congr 2
      dsimp [partialSum, coeffVector]
      rw [← Fin.sum_univ_eq_sum_range
        (fun n => modePower z 0 n (Y n ω))]
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun N => fN N ω) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (θ*pinEnergy (realPin B) z 0 ω)))) := by
        filter_upwards [hHasSum] with ω hω
        have hs := hω.tendsto_sum_nat
        have he := (Real.continuous_exp.tendsto (θ*pinEnergy (realPin B) z 0 ω)).comp
          (hs.const_mul θ)
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp he
  have hfatou := lintegral_liminf_le' (u := atTop) hfmeas
  have hliminf : (fun ω => liminf (fun N => fN N ω) atTop) =ᵐ[P]
          (fun ω => ENNReal.ofReal (Real.exp (θ*pinEnergy (realPin B) z 0 ω))) := by
        filter_upwards [hlim] with ω hω
        exact hω.liminf_eq
  have hfbound : ∀ N, (∫⁻ ω, fN N ω ∂P) ≤ ENNReal.ofReal K := by
        intro N
        rw [← ofReal_integral_eq_lintegral_ofReal (hpartialIB N).1
          (ae_of_all _ fun ω => le_of_lt (Real.exp_pos _))]
        exact ENNReal.ofReal_le_ofReal (hpartialIB N).2
  have hfinite : (∫⁻ ω, ENNReal.ofReal
          (Real.exp (θ*pinEnergy (realPin B) z 0 ω)) ∂P) ≤ ENNReal.ofReal K := by
        calc
          _ = ∫⁻ ω, liminf (fun N => fN N ω) atTop ∂P := by
                symm
                exact lintegral_congr_ae hliminf
          _ ≤ liminf (fun N => ∫⁻ ω, fN N ω ∂P) atTop := hfatou
          _ ≤ ENNReal.ofReal K := by
                calc
                  liminf (fun N => ∫⁻ ω, fN N ω ∂P) atTop ≤
                      limsup (fun N => ∫⁻ ω, fN N ω ∂P) atTop := Filter.liminf_le_limsup
                  _ ≤ ENNReal.ofReal K := Filter.limsup_le_of_le
                    (by isBoundedDefault) (Filter.Eventually.of_forall hfbound)
  have hmeasE : AEMeasurable (fun ω => Real.exp (θ*pinEnergy (realPin B) z 0 ω)) P := by
    exact Real.measurable_exp.comp_aemeasurable
      (((brownian_energy_bound hB z 0).1.aemeasurable).const_mul θ)
  have hfinal : Integrable (fun ω => Real.exp (θ*pinEnergy (realPin B) z 0 ω)) P := by
    refine ⟨hmeasE.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hne : ∀ ω, 0 ≤ Real.exp (θ*pinEnergy (realPin B) z 0 ω) :=
      fun ω => le_of_lt (Real.exp_pos _)
    have hnonneg : (fun ω => ENNReal.ofReal (Real.exp
        (θ*pinEnergy (realPin B) z 0 ω))) =ᵐ[P]
        (fun ω => ENNReal.ofReal ‖Real.exp (θ*pinEnergy (realPin B) z 0 ω)‖) := by
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hne ω)]
    calc
      (∫⁻ ω, ENNReal.ofReal ‖Real.exp (θ*pinEnergy (realPin B) z 0 ω)‖ ∂P) =
          ∫⁻ ω, ENNReal.ofReal (Real.exp
            (θ*pinEnergy (realPin B) z 0 ω)) ∂P := lintegral_congr_ae hnonneg.symm
      _ ≤ ENNReal.ofReal K := hfinite
      _ < ∞ := ENNReal.ofReal_lt_top
  exact ⟨θ,hθ,hfinal⟩

end
end Landau.Sharp
