module
public import Sharp.ShiftCritical28
public import Sharp.ShiftRegular28
public import Sharp.AlignWide28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


variable [NeZero d] {u R η : ℝ}

/-- Separate the compact axial range from the two tails before
using the sequential criterion for the diffusivity ratio. -/
theorem compact_ratio (hd : 2 ≤ d) (hu : 0 < u) (R : ℝ) (hh : 0 < h) (hη : 0 < η)
    (large : ∀ (μ : Measure (Space d)) (j : Fin d) (t a : ℝ) (w : Space d),
      Standard μ → 0 < t → t ≤ 1/2 → w j = 0 → r2 w ≤ 1 → a ≠ 0 → ∀ z,
      branch μ j t a w (z+h) - branch μ j t a w z ≤
        Align.price d (Align.factor d z h / a^2)) (K : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j : Fin d, ∀ μ : Measure (Space d), Standard μ →
      MinDiffusion μ (diffusivity μ j) → diffusivity μ j/t ≤ K → Increments μ j t u R h η := by
  obtain ⟨B,hB,hout⟩ := Align.outside d R hh hη
  refine of_sequential (P := fun j μ t => Increments μ j t u R h η) ?_ K
  intro j ρ τ c hs hm ht hc hc₀
  have hb := bounded_increment (ρ := ρ) (j := j) hd
    (Eventually.of_forall hs) (Eventually.of_forall hm) ht hc hc₀ B hu R hh hη
  filter_upwards [hb,ht.eventually (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2))]
    with n hn ht'
  intro a w hw hw' z hz
  rcases le_total |a| B with ha|ha
  · exact hn a (abs_le.mp ha) w hw hw' z hz
  exact lt_of_le_of_lt
    (large _ j _ _ w (hs n) ht'.1 ht'.2 hw hw' (abs_pos.mp (hB.trans_le ha)) z)
    (hout a ha z ⟨hu.le.trans hz.1,hz.2⟩)

theorem unrestricted (hd : 2 ≤ d) (hu : 0 < u) (R : ℝ) (hh : 0 < h) (hη : 0 < η)
    (large : ∀ (μ : Measure (Space d)) (j : Fin d) (t a : ℝ) (w : Space d),
      Standard μ → 0 < t → t ≤ 1/2 → w j = 0 → r2 w ≤ 1 → a ≠ 0 → ∀ z,
      branch μ j t a w (z+h) - branch μ j t a w z ≤
        Align.price d (Align.factor d z h / a^2))
    (K : ℝ) (wide : ∀ (μ : Measure (Space d)) (j : Fin d) (t a : ℝ) (w : Space d),
      Standard μ → 0 < t → t ≤ 1/2 → r2 w ≤ 1 →
      MinDiffusion μ (diffusivity μ j) → 0 < diffusivity μ j → ∀ z,
      branch μ j t a w (z+h) - branch μ j t a w z ≤
        Align.price d (h^2*(K+1)/(diffusivity μ j/t))) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j : Fin d, ∀ μ : Measure (Space d), Standard μ →
      MinDiffusion μ (diffusivity μ j) → Increments μ j t u R h η := by
  obtain ⟨B,hB,hout⟩ := Align.high_diffusivity d h K hη
  filter_upwards [compact_ratio hd hu R hh hη large B,
    Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with t hc ht j μ hs hm
  rcases le_total (diffusivity μ j/t) B with hb|hb
  · exact hc j μ hs hm hb
  have hp := pos_of_mul_pos_left
    (show 0 < diffusivity μ j * t⁻¹ by rw [← div_eq_mul_inv]; exact hB.trans_le hb)
    (inv_nonneg.mpr ht.1.le)
  intro a w _ hw z _
  exact lt_of_le_of_lt (wide μ j t a w hs ht.1 ht.2 hw hm hp z) (hout _ hb)

#print axioms unrestricted

end Shift

end
end Landau.Sharp
