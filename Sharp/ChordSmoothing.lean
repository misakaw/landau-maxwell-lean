module
public import Sharp.ChordTransport
public import Sharp.TagHeatIBP27
public import Sharp.TagRegular
public import Sharp.ObservationLaw
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable {i : Fin d} {B : ℝ}

theorem TestCap.affine (h : TestCap μ i B) (hr : 0 < r) (z : Space d)
    {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ y, 2*D i φ (z+r • y) - φ (z+r • y)^2 ∂μ) ≤ B/r^2 := by
  have hu : ContDiff ℝ ∞ (fun y => φ (z+r • y)) := by fun_prop
  have hk := tag_gauss_compact hc z hr.ne'
  have he := h (fun y => r*φ (z+r • y)) (contDiff_const.mul hu)
    (hk.mul_left (f := fun _ => r))
  rw [le_div_iff₀ (by positivity : 0 < r^2),← integral_mul_const]
  refine le_trans (le_of_eq ?_) he
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [D_mul i y (contDiff_const (c := r)) hu,D_const,D_affine i z y _ hφ]
  ring

theorem TestCap.mix [IsProbabilityMeasure μ] (h : TestCap μ i B)
    (hr : 0 < r) (hs : 0 < s) :
    TestCap (law (logMix μ r s)) i (B/r^2) := by
  have := prob_logMix μ r hs
  have := normalNoise_prob d hs
  intro φ hφ hc
  obtain ⟨hf,hk⟩ := dual_test_compact i hφ hc
  let F := fun x => 2*D i φ x - φ x^2
  have hm : Mean (law (logMix μ r s)) (∫ x, F x ∂law (logMix μ r s)) F :=
    ⟨hf.integrable_of_hasCompactSupport hk,rfl⟩
  have hy := hm.preserving (observe_law (MeasurePreserving.id μ) r hs)
  rw [← hy.value,integral_prod_symm _ hy.integrable]
  exact (integral_mono hy.integrable.integral_prod_right (integrable_const (B/r^2))
    (fun z => h.affine hr z hφ hc)).trans_eq (by simp)

theorem TestCap.mix_info [IsProbabilityMeasure μ] (h : TestCap μ i B)
    (hm : SecondMoments μ) (hr : 0 < r) (hs : 0 < s) :
    r^2 * info (logMix μ r s) i ≤ B := by
  have := prob_logMix μ r hs
  rw [mul_comm,← le_div_iff₀ (by positivity : 0 < r^2)]
  exact compact_score_test_bound (hm.prepared_mix_general r hs) i _ (h.mix hr hs)

#print axioms TestCap.mix_info

end
end Landau.Sharp
