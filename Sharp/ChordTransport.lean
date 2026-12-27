module
public import Sharp.ChordKernel
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


open Landau.Velocity.Atom

def TestCap (μ : Measure (Space d)) (i : Fin d) (B : ℝ) : Prop :=
  ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, 2 * D i φ x - φ x^2 ∂μ) ≤ B

theorem dual_test_compact {φ : Space d → ℝ} (i : Fin d)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Continuous (fun x => 2 * D i φ x - φ x^2) ∧
      HasCompactSupport (fun x => 2 * D i φ x - φ x^2) := by
  have hs : HasCompactSupport (fun x => φ x^2) := by
    simp only [sq]
    exact hc.mul_right
  have hd : HasCompactSupport (D i φ) := hc.fderiv_apply ℝ (e i)
  exact ⟨(continuous_const.mul (smooth_D i hφ).continuous).sub (hφ.continuous.pow 2),
    (hd.mul_left (f := fun _ => 2)).sub hs⟩

variable [NeZero d]

theorem clock_point_law (E : Experiment d) (μ : Measure (Space d)) (z : Space d)
    (ht : 0 < t) :
    MeasurePreserving (clockPosition E μ t) (E.P.prod (Measure.dirac z)) (tagLaw μ z t t) := by
  let ρ := Measure.dirac z
  have hj : (clockSystem μ t).gridLaw ρ 1 1 = (Walk.physical μ).gridLaw ρ t t := by
    funext n
    apply ProbabilityMeasure.toMeasure_injective
    change (clockSystem μ t).law ρ (mesh 1 n) (grid (mesh 1 n) 1) =
      (Walk.physical μ).law ρ (mesh t n) (grid (mesh t n) t)
    rw [grid_end zero_lt_one,grid_end ht,Walk.System.law,Walk.System.law,clock_step μ ht.le]
    simp [mesh]
  refine ⟨clock_meas _ _ _,?_⟩
  rw [clockPosition,E.flow_law _ (dirac_second z) zero_le_one]
  change (clockSystem μ t).curve ρ 1 1 = (Walk.physical μ).curve ρ t t
  rw [Walk.System.curve,Walk.System.curve,hj]

theorem test_from_points (hv : MomentFlow ν) (he : ν 0 = μ) (ht : 0 < t)
    {i : Fin d} {B : ℝ} (h : ∀ z, TestCap (tagLaw μ z t t) i B) :
    TestCap (ν t) i B := by
  obtain ⟨E,_,_,_⟩ := universal_realization hv.dim
  have := (show Standard μ from he ▸ hv.normal 0 le_rfl).prob
  have := (hv.normal t ht.le).prob
  intro φ hφ hc
  let F := fun x => 2 * D i φ x - φ x^2
  obtain ⟨hf,hk⟩ := dual_test_compact i hφ hc
  have hm : Mean (ν t) (∫ x, F x ∂ν t) F := ⟨hf.integrable_of_hasCompactSupport hk,rfl⟩
  have hy := hm.preserving (clock_law E hv he ht)
  rw [← hy.value, integral_prod_symm _ hy.integrable]
  refine le_trans (integral_mono hy.integrable.integral_prod_right (integrable_const B)
    (fun z => ?_)) (by simp)
  have hP := clock_point_law E μ z ht
  have : IsProbabilityMeasure (tagLaw μ z t t) :=
    (Walk.physical μ).curve_prob (μ := Measure.dirac z) t t
  have hu : Mean (tagLaw μ z t t) (∫ x, F x ∂tagLaw μ z t t) F :=
    ⟨hf.integrable_of_hasCompactSupport hk,rfl⟩
  have hz := hu.preserving hP
  have hh := hz.value
  have hhg : Measurable (fun p => F (clockPosition E μ t p)) :=
    hf.measurable.comp (clock_meas E μ t)
  rw [Measure.prod_dirac,integral_map (by fun_prop) hhg.aestronglyMeasurable] at hh
  exact hh.le.trans (h z φ hφ hc)

theorem chord_measure_test (hv : MomentFlow ν) (he : ν 0 = μ)
    {δ β : ℝ} (hδ : MinDiffusion μ δ) (hβ : δ < β) (htop : β ≤ 2)
    (hu : ∀ i, diffusivity μ i ≤ β) (ht : 0 < t) (i : Fin d) :
    TestCap (ν t) i (chordInfo μ δ β t i) :=
  test_from_points hv he ht fun z _ hφ hc =>
    chord_weak hv.dim (he ▸ hv.normal 0 le_rfl) hδ hβ htop hu ht z i hφ hc

#print axioms chord_measure_test

end
end Landau.Sharp
