module

public import Landau.WalkSegments

@[expose] public section

/-! Uniform bounds for increments of discrete test pairings. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000


variable {d : ℕ} {μ : Measure (Space d)} [IsProbabilityMeasure μ]
  {H C T t ε : ℝ} {φ ψ : Space d → ℝ}

theorem pairing_le (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (h : ∀ x, |φ x| ≤ C) : |pairing μ φ| ≤ C := by
  have he := norm_integral_le_of_norm_le_const (μ := μ) (f := φ)
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (h x))
  simpa only [Real.norm_eq_abs,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one,pairing] using he

theorem pairing_diff (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hψ : Continuous ψ) (hk : HasCompactSupport ψ)
    (h : ∀ x, |φ x-ψ x| ≤ C) : |pairing μ φ-pairing μ ψ| ≤ C := by
  unfold pairing
  rw [← integral_sub (hφ.integrable_of_hasCompactSupport hc)
    (hψ.integrable_of_hasCompactSupport hk)]
  exact pairing_le _ h

namespace System
variable {S : System d} [NeZero d]

def observe (S : System d) (μ : Measure (Space d)) (H : ℝ) (φ : Space d → ℝ) (n k : ℕ) :=
  pairing (S.law μ (mesh H n) k) φ

theorem Growth.step_error (h : S.Growth C T) (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (hh : 0 < H) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (he : 0 < ε) :
    ∀ᶠ n in refineNat, ∀ k : ℕ, k*mesh H n ∈ Icc 0 T →
      |S.observe μ H φ n (k+1) - S.observe μ H φ n k -
        mesh H n * pairing (S.law μ (mesh H n) k) (S.op (k*mesh H n) φ)| ≤ mesh H n*ε := by
  obtain ⟨B,hb⟩ := hc.exists_bound_of_continuous hφ.continuous
  filter_upwards [(mesh_right hh).eventually (h.consistency hφ hc he)] with n hn
  intro k hk
  let _ := S.law_prob (μ := μ) (mesh H n) k
  have hi := S.average_integrable (μ := S.law μ (mesh H n) k)
    hφ.continuous hb (mesh H n) (k*mesh H n)
  have hj : Integrable φ (S.law μ (mesh H n) k) :=
    hφ.continuous.integrable_of_hasCompactSupport hc
  have hv := ((S.op_smooth (k*mesh H n) hφ).continuous.integrable_of_hasCompactSupport
    (μ := S.law μ (mesh H n) k) (S.op_compact _ hc)).const_mul (mesh H n)
  unfold observe
  rw [S.test_step hφ.continuous hb]
  unfold pairing
  rw [← integral_sub hi hj,← integral_const_mul,← integral_sub (hi.sub' hj) hv]
  exact pairing_le _ (hn _ hk)

theorem Growth.grid_lipschitz (h : S.Growth C T) (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (hh : 0 < H) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ L > 0, ∀ᶠ n in refineNat, ∀ i j : ℕ, i*mesh H n ∈ Icc 0 T → j*mesh H n ∈ Icc 0 T →
      |S.observe μ H φ n j - S.observe μ H φ n i| ≤ L * |j*mesh H n - i*mesh H n| := by
  obtain ⟨B,hb,hu⟩ := S.op_bound T hφ hc
  refine ⟨B+1,by positivity,?_⟩
  filter_upwards [h.step_error μ hh hφ hc zero_lt_one] with n he
  intro i j hi hj
  apply grid_inequality (mesh_pos hh n) hi hj
  intro k hk
  let _ := S.law_prob (μ := μ) (mesh H n) k
  have hp := pairing_le (φ := S.op (k*mesh H n) φ) (S.law μ (mesh H n) k)
    (fun x => (Real.norm_eq_abs _).ge.trans (hu _ hk x))
  have hn := mesh_pos hh n
  have he' := abs_le.mp (he k hk)
  have hb' := abs_le.mp hp
  have hl := mul_le_mul_of_nonneg_left hb'.1 hn.le
  have hr := mul_le_mul_of_nonneg_left hb'.2 hn.le
  exact abs_le.mpr ⟨by linarith only [he'.1,hl],by linarith only [he'.2,hr]⟩

theorem Controlled.curve_lipschitz (h : S.Controlled) (hμ : SecondMoments μ) (hh : 0 < H)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hT : 0 ≤ T) :
    ∃ L > 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      |pairing (S.curve μ H t) φ - pairing (S.curve μ H s) φ| ≤ L * |t-s| := by
  obtain ⟨_,hg⟩ := h T hT
  obtain ⟨L,hl,hd⟩ := hg.grid_lipschitz μ hh hφ hc
  refine ⟨L,hl,fun s hs t ht => ?_⟩
  have hv := ((h.test_limit hμ hh ht.1 hφ.continuous hc).sub
    (h.test_limit hμ hh hs.1 hφ.continuous hc)).abs
  have hw := ((grid_limit hh ht.1).sub (grid_limit hh hs.1)).abs.const_mul L
  refine le_of_tendsto_of_tendsto hv hw ?_
  filter_upwards [hd] with n hn
  have hp := mesh_pos hh n
  exact hn _ _ ⟨by positivity,(grid_lower hp hs.1).trans hs.2⟩
    ⟨by positivity,(grid_lower hp ht.1).trans ht.2⟩

end System
end
end Landau.Velocity.Walk
