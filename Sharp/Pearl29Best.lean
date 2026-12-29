module
public import Sharp.Pearl29Project
public import Sharp.TiltMixed28Posterior
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Pearl
variable {d : ℕ}

open scoped RealInnerProductSpace
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {π : Measure Ω} {μ : Measure Ξ} {Y : Ω → Ξ}
  {V Z : Ω → ℝ} {f g q : Ξ → ℝ}

theorem Projects.best (h : Projects π μ Y Z q) (hf : MemLp f 2 μ) :
    (∫ u, (Z u-q (Y u))^2 ∂π) ≤ (∫ u, (Z u-f (Y u))^2 ∂π) := by
  have hu : MemLp (fun u => Z u-q (Y u)) 2 π :=
    h.prior.sub (h.mem.comp_measurePreserving h.map)
  have hv : MemLp (fun u => Z u-f (Y u)) 2 π :=
    h.prior.sub (hf.comp_measurePreserving h.map)
  have he : MemLp (fun x => q x-f x) 2 μ := h.mem.sub hf
  have hw : Integrable (fun u => (Z u-q (Y u))*(q (Y u)-f (Y u))) π :=
    hu.integrable_mul (he.comp_measurePreserving h.map)
  have hx := h.orthogonal he
  have hh := integral_mono (hu.integrable_sq.add (hw.const_mul 2)) hv.integrable_sq
    (fun u => by
      simp only [Pi.add_apply]
      linarith only [sq_nonneg (q (Y u)-f (Y u))])
  simpa only [Pi.add_apply,integral_add hu.integrable_sq (hw.const_mul 2),
    integral_const_mul,hx,mul_zero,add_zero] using hh

theorem Projects.energy (h : Projects π μ Y Z q) :
    (∫ x, (q x)^2 ∂μ) ≤ (∫ u, (Z u)^2 ∂π) := by
  have he : (∫ u, q (Y u)^2 ∂π) = ∫ x, q x^2 ∂μ := by
    have hm := h.mem.aestronglyMeasurable.pow 2
    rw [← h.map.map_eq] at hm ⊢
    exact (integral_map h.map.measurable.aemeasurable hm).symm
  have ha := TiltMixed.pair_square h.prior (h.mem.comp_measurePreserving h.map)
  have ht := h.pair h.mem
  simp only [Function.comp_apply,← sq] at ha ht
  rw [← ht,he] at ha
  by_contra! hu
  exact (mul_lt_mul_of_pos_right hu
    (lt_of_le_of_lt (integral_nonneg fun _ => sq_nonneg _) hu)).not_ge (by rwa [← sq])

#print axioms Projects.best
#print axioms Projects.energy

end Pearl
end
end Landau.Sharp
