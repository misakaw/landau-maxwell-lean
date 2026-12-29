module
public import Sharp.Pearl29Volume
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

open Landau.Velocity.LocalLimit Landau.Velocity.Atom Landau.Angular Landau.Sharp.Dual
open Glide
variable {k : Fin d} {n : ℕ} {g f z p q w : Space d → ℝ}
  {F P : ℕ → Space d → ℝ} {R : ℕ → Packet d} {μ : Measure (Space d)}
  {a b t u c r s L M K B : ℝ}

def trim (t : ℝ) (p : Space d → ℝ) (x : Space d) := p x / (1+t*|p x|)

theorem trim_cont (ht : 0 < t) (hp : Continuous p) : Continuous (trim t p) :=
  hp.div (continuous_const.add (continuous_const.mul hp.abs)) fun x =>
    ne_of_gt (by positivity)

theorem trim_cap (ht : 0 < t) (p : Space d → ℝ) (x : Space d) : |trim t p x| ≤ 1/t := by
  unfold trim
  rw [abs_div,abs_of_pos (by positivity : 0 < 1+t*|p x|),
    div_le_div_iff₀ (by positivity) ht]
  linarith only []

theorem trim_bound (ht : 0 < t) (hf : Regular k f p 1 3)
    (hp : Continuous p) : Bound (loss f p (trim t p)) (t^2*3) := by
  apply (hf.moment.scale (sq_nonneg t)).mono
    (hf.int.aestronglyMeasurable.mul ((hp.sub (trim_cont ht hp)).pow 2).aestronglyMeasurable)
    (fun x => mul_nonneg (hf.nonneg x) (sq_nonneg _))
  intro x
  have hh : |p x-trim t p x| ≤ t*(p x)^2 := by
    have he : p x - trim t p x = p x*(t*|p x|)/(1+t*|p x|) := by
      have hn : 0 < 1+t*|p x| := by positivity
      unfold trim
      field_simp
      ring
    rw [he,abs_div,abs_of_pos (by positivity : 0 < 1+t*|p x|),
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ t*|p x|),
      mul_left_comm,← sq,sq_abs]
    exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))
  have hb := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hb
  exact (mul_le_mul_of_nonneg_left hb (hf.nonneg x)).trans_eq (by unfold Glide.quad; ring)

theorem bounded_four (hf : Regular k f p 1 3) (hw : Continuous w)
    (hc : ∀ x, |w x| ≤ B) : Bound (Glide.quad f w) (B^4) := by
  have hi : Bound f 1 := ⟨hf.int,hf.unit.le⟩
  have he := hi.scale (show 0 ≤ B^4 by positivity)
  rw [mul_one] at he
  refine he.mono (hf.int.aestronglyMeasurable.mul (hw.pow 4).aestronglyMeasurable)
    (fun x => mul_nonneg (hf.nonneg x) (by positivity)) fun x => ?_
  have hb := pow_le_pow_left₀ (abs_nonneg _) (hc x) 4
  rw [show |w x|^4 = w x^4 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs,pow_mul] ] at hb
  exact (mul_le_mul_of_nonneg_left hb (hf.nonneg x)).trans_eq (mul_comm _ _)

#print axioms trim_bound
#print axioms bounded_four

end Pearl
end
end Landau.Sharp
