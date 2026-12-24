module

public import Landau.AffineSystem

@[expose] public section

/-! Mean-square variation of the coefficients on short time intervals.
The estimate is uniform over all fine step sizes and all channels. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


namespace System
variable {S : System d} {T C r ε : ℝ} [NeZero d]

def Variation (S : System d) (x : Space d) (T r ε : ℝ) : Prop :=
  ∀ δ, 0 < δ → δ ≤ 1 → ∀ s ∈ Icc 0 T, ∀ k l : ℕ, k ≤ l → l*δ ≤ T →
    |l*δ-s| ≤ r → l*δ-k*δ ≤ 2*r →
    ∃ H : Seed d → ℝ, Past l H ∧ (∫ w, H w ∂toss d) ≤ ε ∧
      ∀ (w : Seed d) (a : Option (Channel d)),
        r2 (S.coeff a (l*δ) (S.sample δ x l w) - S.coeff a s (S.sample δ x k w)) ≤ H w

theorem Affine.variation_limit (h : S.Affine) (x : Space d)
    (hT : 0 ≤ T) (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), S.Variation x T r ε := by
  obtain ⟨C,hg⟩ := h.controlled T hT
  have hc := hg.nonneg
  let A := Real.exp ((1+3*C)*T) * weight x
  have ha : 0 < A := mul_pos (Real.exp_pos _) (weight_pos _)
  let η := ε/2/A
  have hp : 0 < η := by unfold η; positivity
  have hη : η*A = ε/2 := div_mul_cancel₀ _ ha.ne'
  let B := lipRate d C
  have hb : 0 ≤ B := by unfold B lipRate; positivity
  let K := 1+incrementBound C T x
  have hk : 0 ≤ K := add_nonneg zero_le_one (incrementBound_pos _ _ _).le
  have hl : Tendsto (fun r : ℝ => B*(K*(2*r))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hf : Continuous (fun r : ℝ => B*(K*(2*r))) := by fun_prop
    simpa only [mul_zero] using (hf.continuousWithinAt (x:=0) (s:=Ioi (0:ℝ))).tendsto
  filter_upwards [h.variation hg hp,hl.eventually_le_const (half_pos he)] with r hr hh
  intro δ hδ hd s hs k l hkl hl hs' hlen
  let X := S.sample δ x
  let U := fun w => r2 (X l w - X k w)
  let V := fun w => weight (X k w)
  let H := fun w => B * U w + η * V w
  have hu : Past l U := (difference_past S δ x hkl).comp r2
  have hv : Past l V := ((iterate_past (S.step δ) x k).mono hkl).comp weight
  have hw : Past l H := (hu.pair hv).comp fun p => B*p.1 + η*p.2
  refine ⟨H,hw,?_,fun w a => hr a s hs (l*δ) ⟨by positivity,hl⟩ hs' _ _⟩
  have h₁ : (∫ w, U w ∂toss d) ≤ K*(2*r) :=
    (hg.increment_second x hδ hd hkl hl).trans (mul_le_mul_of_nonneg_left hlen hk)
  have h₂ : (∫ w, V w ∂toss d) ≤ A :=
    hg.sample_weight x hδ.le hd ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkl) hδ.le).trans hl)
  unfold H
  rw [integral_add (hu.int.const_mul _) (hv.int.const_mul _),integral_const_mul,integral_const_mul]
  exact (add_le_add ((mul_le_mul_of_nonneg_left h₁ hb).trans hh)
    ((mul_le_mul_of_nonneg_left h₂ hp.le).trans_eq hη)).trans_eq (add_halves ε)

end System

end
end Landau.Velocity.Walk
