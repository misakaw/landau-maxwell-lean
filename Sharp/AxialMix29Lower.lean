module
public import Sharp.AxialMix29Estimate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace AxialMix
variable {d : ℕ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular Landau.Velocity.Walk
open ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V W : Ω → ℝ} {c v a b x y : ℝ}

theorem support_one {F G A B r D : ℝ} (hf : 0 < F) (hg : 0 < G)
    (ha : 0 < A) (hb : 0 < B)
    (he : Real.log A+r-D ≤ Real.log B) :
    A*(1+Real.log F-Real.log G-D)+A*r ≤ B*(F/G) := by
  have hh := Real.log_le_sub_one_of_pos (div_pos (mul_pos hb (div_pos hf hg)) ha)
  rw [Real.log_div (mul_pos hb (div_pos hf hg)).ne' ha.ne',
    Real.log_mul hb.ne' (div_pos hf hg).ne',Real.log_div hf.ne' hg.ne'] at hh
  rw [← mul_add,mul_comm A,← le_div_iff₀ ha]
  linarith only [he,hh]

theorem support_result {F G N t D : ℝ} (hf : 0 < F) (hg : 0 < G)
    (he : F*(1+Real.log F-Real.log G-D)+t*N ≤ G*(F/G)) :
    Real.log F+t*(N/F)-D ≤ Real.log G := by
  rw [mul_div_cancel₀ _ hg.ne'] at he
  rw [← mul_div_assoc]
  have hh : t*N/F ≤ Real.log G - Real.log F + D := by
    rw [div_le_iff₀ hf]
    linarith only [he]
  linarith only [hh]

theorem Valid.lower_log (h : Valid c V) (P : Measure Ω) [IsProbabilityMeasure P]
    (x t : ℝ) :
    Real.log (density P V x)+t*score P V x-t^2/(2*c) ≤
      Real.log (density P V (x+t)) := by
  let F := density P V x
  let G := density P V (x+t)
  let L := 1+Real.log F-Real.log G-t^2/(2*c)
  have hf := h.density_pos P x
  have hg := h.density_pos P (x+t)
  have hi := ((h.component P x).mul_const L).add ((h.term P x).const_mul t)
  have hj := (h.component P (x+t)).mul_const (F/G)
  have hb : (∫ w, normal (V w) x*L+t*(normal (V w) x*(-x/V w)) ∂P) ≤
      ∫ w, normal (V w) (x+t)*(F/G) ∂P := by
    refine integral_mono hi hj fun w => ?_
    have hs := support_one hf hg (normal_pos (h.positive w) x)
      (normal_pos (h.positive w) (x+t)) (normal_log h.pos (h.lower w) x t)
    change normal (V w) x*L+t*(normal (V w) x*(-x/V w)) ≤ _
    rw [mul_left_comm t]
    exact hs
  rw [integral_add ((h.component P x).mul_const L) ((h.term P x).const_mul t),
    integral_mul_const,integral_const_mul,integral_mul_const] at hb
  exact support_result hf hg hb

#print axioms Valid.lower_log

end AxialMix
end
end Landau.Sharp
