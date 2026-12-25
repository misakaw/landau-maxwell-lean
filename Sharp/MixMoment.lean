module
public import Sharp.WeightedShift
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000



structure SmoothNoise (f : ℝ → ℝ) (L : ℝ) : Prop where
  measurable : Measurable f
  range : ∀ x, f x ∈ Ioc (0:ℝ) L
  integrable : Integrable f
  one : (∫ x, f x) = 1
  moment : Integrable (fun x => x^2*f x)

variable {f : ℝ → ℝ} {P : Measure ℝ} [IsProbabilityMeasure P] {L : ℝ}

theorem shifted_second (hf : SmoothNoise f L) (hp : Integrable (fun x => x^2) P) :
    Integrable (fun z => z^2*shiftNoise P f z) ∧
      (∫ z, z^2*shiftNoise P f z) ≤ 2*(∫ z, z^2*f z) + 2*(∫ x, x^2 ∂P) := by
  let H := fun z => z^2*f z
  have hHm : Measurable H := (measurable_id.pow_const 2).mul hf.measurable
  have hw := weighted_shift hf.measurable hf.integrable
    (show Measurable (fun x : ℝ => x^2) by fun_prop) hp
  have hu := shift_average P H hHm hf.moment
  have hn (z : ℝ) : ‖f z‖ ≤ L := by
    rw [Real.norm_eq_abs,abs_of_pos (hf.range z).1]
    exact (hf.range z).2
  have hreg := (noise_regular P hf.measurable hn).1
  let G := fun z => 2*(∫ x, H (z-x) ∂P)+2*(∫ x, x^2*f (z-x) ∂P)
  have hG : Integrable G := (hu.1.const_mul 2).add (hw.1.const_mul 2)
  have htop (z : ℝ) : ‖z^2*shiftNoise P f z‖ ≤ G z := by
    have hm : Measurable (fun x : ℝ => f (z-x)) := hf.measurable.comp (by fun_prop)
    have ha : Integrable (fun x : ℝ => f (z-x)) P :=
      (integrable_const L).mono' hm.aestronglyMeasurable (ae_of_all _ fun _ => hn _)
    have hb : Integrable (fun x : ℝ => x^2*f (z-x)) P :=
      hp.mul_bdd hm.aestronglyMeasurable (ae_of_all _ fun _ => hn _)
    have hH : Integrable (fun x : ℝ => H (z-x)) P := by
      have hg : Integrable (fun x : ℝ => 2*z^2*f (z-x)+2*(x^2*f (z-x))) P :=
        (ha.const_mul _).add (hb.const_mul _)
      apply hg.mono' (hHm.comp (show Measurable (fun x : ℝ => z-x) by fun_prop)).aestronglyMeasurable
      filter_upwards with x
      change ‖(z-x)^2*f (z-x)‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf.range _).1.le)]
      linarith only [mul_nonneg (sq_nonneg (z+x)) (hf.range (z-x)).1.le]
    have hpos : 0 ≤ shiftNoise P f z := integral_nonneg (fun x => (hf.range _).1.le)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg z) hpos)]
    unfold G shiftNoise
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add (hH.const_mul 2) (hb.const_mul 2)]
    apply integral_mono (ha.const_mul _) ((hH.const_mul _).add (hb.const_mul _))
    intro x
    simp only [Pi.add_apply,H]
    linarith only [mul_nonneg (sq_nonneg (z-2*x)) (hf.range (z-x)).1.le]
  have hm' : Measurable (fun z => z^2*shiftNoise P f z) :=
    (measurable_id.pow_const 2).mul hreg
  have hi := hG.mono' hm'.aestronglyMeasurable (ae_of_all _ htop)
  refine ⟨hi,?_⟩
  refine (integral_mono hi hG (fun z => (le_abs_self _).trans (htop z))).trans ?_
  unfold G
  rw [integral_add (hu.1.const_mul 2) (hw.1.const_mul 2),integral_const_mul,
    integral_const_mul,hu.2,hw.2,hf.one,mul_one]

#print axioms shifted_second

end
end Landau.Sharp
