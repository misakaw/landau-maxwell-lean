module

public import Landau.BlendEscape

@[expose] public section

/-!
# The exact production limit at fixed energy fraction

For the lower bound we truncate each Fisher integrand by its pointwise
limit. This avoids all spatial cutoff limits at this step.
-/

namespace Landau.Velocity.Radial
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {φ : Space d → ℝ} {a b t s ε η : ℝ}

theorem integral_squeeze {F : ℝ → Space d → ℝ} {g : Space d → ℝ} {B : ℝ → ℝ}
    {c : ℝ} (hg : Mean volume c g) (hp : ∀ x, 0 ≤ g x)
    (hf : ∀ᶠ ε in 𝓝[>] (0:ℝ), Integrable (F ε) ∧ (∀ x, 0 ≤ F ε x) ∧
      (∫ x, F ε x) ≤ B ε)
    (hlim : ∀ x, Tendsto (fun ε => F ε x) (𝓝[>] 0) (𝓝 (g x)))
    (hb : Tendsto B (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun ε => ∫ x, F ε x) (𝓝[>] 0) (𝓝 c) := by
  let H (ε : ℝ) (x : Space d) := min (F ε x) (g x)
  have hi : ∀ᶠ ε in 𝓝[>] (0:ℝ), Integrable (H ε) := by
    filter_upwards [hf] with ε he
    exact he.1.inf hg.integrable
  have hh : Tendsto (fun ε => ∫ x, H ε x) (𝓝[>] 0) (𝓝 c) := by
    rw [← hg.value]
    apply tendsto_integral_filter_of_dominated_convergence (F := H) g
      (hi.mono fun _ he => he.aestronglyMeasurable) _ hg.integrable
    · refine ae_of_all _ fun x => ?_
      simpa only [min_self] using! (hlim x).min (tendsto_const_nhds (x := g x))
    · filter_upwards [hf] with ε he
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ H ε x from le_min (he.2.1 x) (hp x))]
      exact min_le_right _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh hb ?_ (hf.mono fun _ he => he.2.2)
  filter_upwards [hf,hi] with ε he hi'
  exact integral_mono hi' he.1 (fun _ => min_le_left _ _)

def limitD (d : ℕ) (η t : ℝ) : ℝ := d / remaining η t - d

namespace Fraction
variable (h : Fraction η)
include h

theorem coordinate_limit (ht : 0 ≤ t) (i : Fin d) :
    Tendsto (fun ε => ∫ x, integrand i (profile η ε t) x) (𝓝[>] 0) (𝓝 (1/remaining η t)) := by
  have hu := (one_limit.div (cold_limit η t) (h.remains ht).ne').add (h.hot_small t)
  rw [add_zero] at hu
  apply integral_squeeze (mean_single i (h.remains ht))
    (fun x => div_nonneg (sq_nonneg _) (gauss_pos x (h.remains ht)).le)
    _ (fun x => h.integrand_limit ht x i) hu
  filter_upwards [Ioo_mem_nhdsGT h.pos] with ε he
  have hh := (h.blend he).evolve ht
  exact ⟨hh.fisher_integrable i,hh.integrand_nonneg i,hh.upper i⟩

theorem production_limit (hd : 2 ≤ d) (ht : 0 ≤ t) :
    Tendsto (fun ε => (closedD (profile (d := d) η ε t)).toReal)
      (𝓝[>] 0) (𝓝 (limitD d η t)) := by
  have hh := (tendsto_finsetSum (f := fun i ε => ∫ x, integrand i (profile η ε t) x)
    (a := fun _ : Fin d => 1/remaining η t) Finset.univ
    (fun i _ => h.coordinate_limit ht i)).sub_const (d:ℝ)
  have he : (∑ _ : Fin d, 1/remaining η t) - d = limitD d η t := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,limitD]
    ring
  rw [he] at hh
  apply hh.congr'
  filter_upwards [Ioo_mem_nhdsGT h.pos] with ε hε
  exact (((h.blend hε).evolve ht).production hd).symm

end Fraction
end
end Landau.Velocity.Radial
