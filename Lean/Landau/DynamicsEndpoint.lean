module

public import Landau.DynamicsGraph
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

/-!
# Endpoint convergence of density roots

The square root map is one half-Hölder in the natural density norm.  This
turns strong `L¹` convergence of nonnegative densities into strong `L²`
convergence of their roots, which is the topology used by the graph-energy
lower-semicontinuity theorem.
-/

namespace Landau.Dynamics

open MeasureTheory
open Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ}

theorem sqrt_sub_sq_le_abs_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  by_cases hab : b ≤ a
  · have hs : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hab
    have hdiff : 0 ≤ Real.sqrt a - Real.sqrt b := sub_nonneg.mpr hs
    have hsum : Real.sqrt a - Real.sqrt b ≤ Real.sqrt a + Real.sqrt b := by
      have hb' := Real.sqrt_nonneg b
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    calc
      (Real.sqrt a - Real.sqrt b) ^ 2 =
          (Real.sqrt a - Real.sqrt b) * (Real.sqrt a - Real.sqrt b) := by ring
      _ ≤ (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) :=
        mul_le_mul_of_nonneg_left hsum hdiff
      _ = a - b := by
        have hsa' : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
        have hsb' : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
        nlinarith [hsa', hsb']
  · have hba : a ≤ b := le_of_not_ge hab
    have hs : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hba
    have hdiff : 0 ≤ Real.sqrt b - Real.sqrt a := sub_nonneg.mpr hs
    have hsum : Real.sqrt b - Real.sqrt a ≤ Real.sqrt b + Real.sqrt a := by
      have ha' := Real.sqrt_nonneg a
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hba)]
    calc
      (Real.sqrt a - Real.sqrt b) ^ 2 =
          (Real.sqrt b - Real.sqrt a) * (Real.sqrt b - Real.sqrt a) := by ring
      _ ≤ (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) :=
        mul_le_mul_of_nonneg_left hsum hdiff
      _ = -(a - b) := by
        have hsa' : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
        have hsb' : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
        nlinarith [hsa', hsb']

theorem integral_sqrt_sub_sq_le {ρ σ : Landau.Velocity.Space d → ℝ}
    (hρ : Integrable ρ) (hσ : Integrable σ)
    (hρ₀ : ∀ x, 0 ≤ ρ x) (hσ₀ : ∀ x, 0 ≤ σ x) :
    (∫ x, (Real.sqrt (ρ x) - Real.sqrt (σ x)) ^ 2) ≤
      ∫ x, |ρ x - σ x| := by
  have hsub : Integrable (fun x : Landau.Velocity.Space d => ρ x - σ x) := hρ.sub hσ
  have habs : Integrable (fun x : Landau.Velocity.Space d => |ρ x - σ x|) := hsub.norm
  have hroot : Integrable (fun x : Landau.Velocity.Space d =>
      (Real.sqrt (ρ x) - Real.sqrt (σ x)) ^ 2) := by
    refine habs.mono' (((hρ.aemeasurable.sqrt.aestronglyMeasurable).sub
      (hσ.aemeasurable.sqrt.aestronglyMeasurable)).pow 2) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sqrt_sub_sq_le_abs_sub (hρ₀ x) (hσ₀ x)
  exact integral_mono_ae hroot habs <| ae_of_all _ fun x =>
    sqrt_sub_sq_le_abs_sub (hρ₀ x) (hσ₀ x)

/-- The canonical `L²` representative of the square root of a nonnegative
integrable density. -/
noncomputable def densityRootL2 (ρ : Landau.Velocity.Space d → ℝ)
    (hρ : Integrable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) : VelocityL2 d := by
  have hs : AEStronglyMeasurable (fun x => Real.sqrt (ρ x)) volume :=
    hρ.aemeasurable.sqrt.aestronglyMeasurable
  have hsq : Integrable (fun x => (Real.sqrt (ρ x)) ^ 2) := by
    have hEq : ρ =ᵐ[volume] fun x => (Real.sqrt (ρ x)) ^ 2 :=
      ae_of_all _ fun x => (Real.sq_sqrt (hρ₀ x)).symm
    exact hρ.congr hEq
  exact (memLp_two_iff_integrable_sq hs).2 hsq |>.toLp (fun x => Real.sqrt (ρ x))

theorem densityRootL2_sub_norm_sq {ρ σ : Landau.Velocity.Space d → ℝ}
    (hρ : Integrable ρ) (hσ : Integrable σ)
    (hρ₀ : ∀ x, 0 ≤ ρ x) (hσ₀ : ∀ x, 0 ≤ σ x) :
    ‖densityRootL2 ρ hρ hρ₀ - densityRootL2 σ hσ hσ₀‖ ^ 2 =
      ∫ x, (Real.sqrt (ρ x) - Real.sqrt (σ x)) ^ 2 := by
  have hρ₂ : MemLp (fun x => Real.sqrt (ρ x)) 2 volume :=
    (memLp_two_iff_integrable_sq
      hρ.aemeasurable.sqrt.aestronglyMeasurable).2 <| by
      have hEq : ρ =ᵐ[volume] fun x => (Real.sqrt (ρ x)) ^ 2 :=
        ae_of_all _ fun x => (Real.sq_sqrt (hρ₀ x)).symm
      exact hρ.congr hEq
  have hσ₂ : MemLp (fun x => Real.sqrt (σ x)) 2 volume :=
    (memLp_two_iff_integrable_sq
      hσ.aemeasurable.sqrt.aestronglyMeasurable).2 <| by
      have hEq : σ =ᵐ[volume] fun x => (Real.sqrt (σ x)) ^ 2 :=
        ae_of_all _ fun x => (Real.sq_sqrt (hσ₀ x)).symm
      exact hσ.congr hEq
  change ‖hρ₂.toLp (fun x => Real.sqrt (ρ x)) - hσ₂.toLp (fun x => Real.sqrt (σ x))‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq]
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hρ₂.toLp _) (hσ₂.toLp _),
    hρ₂.coeFn_toLp, hσ₂.coeFn_toLp] with x hsub hr hs
  rw [Real.inner_apply]
  rw [hsub, Pi.sub_apply, hr, hs]
  ring

theorem densityRootL2_tendsto_of_L1 {ρ : ℕ → Landau.Velocity.Space d → ℝ}
    {ρ₀ : Landau.Velocity.Space d → ℝ}
    (hρ : ∀ n, Integrable (ρ n)) (hρ₀ : Integrable ρ₀)
    (hn : ∀ n x, 0 ≤ ρ n x) (h₀ : ∀ x, 0 ≤ ρ₀ x)
    (hL1 : Tendsto (fun n => ∫ x, |ρ n x - ρ₀ x|) atTop (𝓝 0)) :
    Tendsto (fun n => densityRootL2 (ρ n) (hρ n) (hn n)) atTop
      (𝓝 (densityRootL2 ρ₀ hρ₀ h₀)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hsq : Tendsto (fun n =>
      ‖densityRootL2 (ρ n) (hρ n) (hn n) - densityRootL2 ρ₀ hρ₀ h₀‖ ^ 2)
      atTop (𝓝 0) := by
    rw [show (fun n =>
      ‖densityRootL2 (ρ n) (hρ n) (hn n) - densityRootL2 ρ₀ hρ₀ h₀‖ ^ 2) =
        fun n => ∫ x, (Real.sqrt (ρ n x) - Real.sqrt (ρ₀ x)) ^ 2 from by
          funext n
          exact densityRootL2_sub_norm_sq (hρ n) hρ₀ (hn n) h₀]
    apply squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _)
      (fun n => integral_sqrt_sub_sq_le (hρ n) hρ₀ (hn n) h₀) hL1
  have hdist : Tendsto (fun n =>
      ‖densityRootL2 (ρ n) (hρ n) (hn n) - densityRootL2 ρ₀ hρ₀ h₀‖)
      atTop (𝓝 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    convert hsqrt using 1
    · funext n
      symm
      change Real.sqrt (‖densityRootL2 (ρ n) (hρ n) (hn n) -
        densityRootL2 ρ₀ hρ₀ h₀‖ ^ 2) = _
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    · simp
  filter_upwards [hdist.eventually (Iio_mem_nhds hε)] with n hn'
  simpa [dist_eq_norm] using hn'

/-- Scheffé's lemma in the real-valued form used for the Gaussian endpoint:
pointwise convergence of nonnegative densities with preserved mass implies
strong L¹ convergence. -/
theorem density_L1_tendsto_of_pointwise {ρ : ℕ → Landau.Velocity.Space d → ℝ}
    {ρ₀ : Landau.Velocity.Space d → ℝ}
    (hρ : ∀ n, Integrable (ρ n)) (hρ₀ : Integrable ρ₀)
    (hn : ∀ n x, 0 ≤ ρ n x) (h₀ : ∀ x, 0 ≤ ρ₀ x)
    (hmass : ∀ n, (∫ x, ρ n x) = ∫ x, ρ₀ x)
    (hpoint : ∀ x, Tendsto (fun n => ρ n x) atTop (𝓝 (ρ₀ x))) :
    Tendsto (fun n => ∫ x, |ρ n x - ρ₀ x|) atTop (𝓝 0) := by
  let overlap : ℕ → Landau.Velocity.Space d → ℝ :=
    fun n x => min (ρ n x) (ρ₀ x)
  have hoverlap_int (n : ℕ) : Integrable (overlap n) := by
    refine hρ₀.mono' (((hρ n).aemeasurable.min hρ₀.aemeasurable).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hn n x) (h₀ x))]
    exact min_le_right _ _
  have hoverlap_lim : Tendsto (fun n => ∫ x, overlap n x) atTop (𝓝 (∫ x, ρ₀ x)) := by
    apply tendsto_integral_of_dominated_convergence ρ₀
      (fun n => ((hρ n).aemeasurable.min hρ₀.aemeasurable).aestronglyMeasurable) hρ₀
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hn n x) (h₀ x))]
      exact min_le_right _ _
    · filter_upwards with x
      have hc : Continuous fun z : ℝ => min z (ρ₀ x) :=
        continuous_id.min (continuous_const : Continuous fun _ : ℝ => ρ₀ x)
      have hx := hc.continuousAt.tendsto.comp (hpoint x)
      convert hx using 1
      · funext n
        rfl
      · simp
  have hdist_eq (n : ℕ) :
      (fun x => |ρ n x - ρ₀ x|) = fun x => ρ n x + ρ₀ x - 2 * overlap n x := by
    funext x
    change |ρ n x - ρ₀ x| = ρ n x + ρ₀ x - 2 * min (ρ n x) (ρ₀ x)
    by_cases h : ρ n x ≤ ρ₀ x
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
      ring
    · have h' : ρ₀ x ≤ ρ n x := le_of_not_ge h
      rw [abs_of_nonneg (sub_nonneg.mpr h'), min_eq_right h']
      ring
  have hdist_integral (n : ℕ) :
      (∫ x, |ρ n x - ρ₀ x|) = 2 * (∫ x, ρ₀ x) - 2 * (∫ x, overlap n x) := by
    calc
      (∫ x, |ρ n x - ρ₀ x|) = ∫ x, (ρ n x + ρ₀ x) - 2 * overlap n x := by
        rw [hdist_eq n]
      _ = (∫ x, ρ n x) + (∫ x, ρ₀ x) - 2 * (∫ x, overlap n x) := by
        have hi₁ : Integrable (fun x => ρ n x + ρ₀ x) := (hρ n).add hρ₀
        have hi₂ : Integrable (fun x => 2 * overlap n x) := (hoverlap_int n).const_mul 2
        calc
          (∫ x, (ρ n x + ρ₀ x) - 2 * overlap n x) =
              (∫ x, ρ n x + ρ₀ x) - ∫ x, 2 * overlap n x := integral_sub hi₁ hi₂
          _ = (∫ x, ρ n x) + (∫ x, ρ₀ x) - 2 * (∫ x, overlap n x) := by
            rw [integral_add (hρ n) hρ₀, integral_const_mul]
      _ = 2 * (∫ x, ρ₀ x) - 2 * (∫ x, overlap n x) := by rw [hmass n]; ring
  have hconst : Tendsto (fun _ : ℕ => 2 * (∫ x, ρ₀ x)) atTop
      (𝓝 (2 * (∫ x, ρ₀ x))) := tendsto_const_nhds
  have hlim := hconst.sub (hoverlap_lim.const_mul 2)
  have hlim0 : Tendsto (fun n => 2 * (∫ x, ρ₀ x) - 2 * (∫ x, overlap n x))
      atTop (𝓝 0) := by simpa only [sub_self] using hlim
  exact Tendsto.congr' (Eventually.of_forall fun n => (hdist_integral n).symm) hlim0

end Landau.Dynamics
