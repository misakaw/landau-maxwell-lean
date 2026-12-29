module
public import Landau.BVLimit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Glide
variable {d : ℕ}

open Landau.Velocity.LocalLimit
variable {f g b a p q : Space d → ℝ} {c h t K : ℝ} {k : Fin d}

def step (k : Fin d) (h : ℝ) (f : Space d → ℝ) (x : Space d) :=
  (f (x+h • e k)-f x)/h

theorem step_int (hf : Integrable f) (k : Fin d) (h : ℝ) :
    Integrable (step k h f) :=
  ((hf.comp_add_right (h • e k)).sub' hf).div_const _

theorem step_zero (hf : Integrable f) (k : Fin d) (h : ℝ) :
    (∫ x, step k h f x) = 0 := by
  unfold step
  rw [integral_div,integral_sub (hf.comp_add_right _) hf,integral_add_right_eq_self,
    sub_self,zero_div]

theorem step_stability (hf : Integrable f) (hg : Integrable g)
    (k : Fin d) (hh : 0 < h) :
    gap (step k h f) (step k h g) ≤ 2*gap f g/h := by
  have hi := ((hf.comp_add_right (h • e k)).sub' (hg.comp_add_right (h • e k))).abs
  have hl := (hf.sub' hg).abs
  have ht := ((step_int hf k h).sub' (step_int hg k h)).abs
  refine (integral_mono ht ((hi.add hl).div_const h) ?_).trans (le_of_eq ?_)
  · intro x
    dsimp only [step]
    rw [← sub_div,abs_div,abs_of_pos hh,sub_sub_sub_comm]
    exact div_le_div_of_nonneg_right (abs_sub _ _) hh.le
  simp only [Pi.add_apply]
  rw [integral_div,integral_add hi hl]
  change (gap (fun x => f (x+h • e k)) (fun x => g (x+h • e k))+gap f g)/h = _
  rw [gap_translate,two_mul]

/-- A pointwise lower tangent estimate controls the L¹ error of a
one-sided difference, since both first-order terms integrate to zero. -/
theorem remainder (hf : Integrable f) (hb : Integrable b)
    (hnn : ∀ x, 0 ≤ f x) (hc : 0 ≤ c) (hu : (∫ x, f x) = 1) (hz : (∫ x, b x) = 0)
    (hh : 0 < h)
    (ht : ∀ x, f x+h*b x-c*h^2/2*f x ≤ f (x+h • e k)) :
    gap b (step k h f) ≤ c*h := by
  have hs := step_int hf k h
  have hi := ((hf.const_mul (c*h)).sub' hb).add hs
  unfold gap
  refine (integral_mono (hb.sub' hs).abs hi ?_).trans (le_of_eq ?_)
  · intro x
    have he : b x - step k h f x ≤ c*h/2*f x := by
      unfold step
      rw [sub_le_comm,le_div_iff₀ hh]
      linarith only [ht x]
    have hn := mul_nonneg (mul_nonneg hc hh.le) (hnn x)
    rw [abs_le]
    simp only [Pi.add_apply]
    constructor <;> linarith only [he,hn]
  simp only [Pi.add_apply]
  rw [integral_add ((hf.const_mul _).sub' hb) hs,integral_sub (hf.const_mul _) hb,
    integral_const_mul,hu,hz,step_zero hf]
  ring

#print axioms remainder
#print axioms step_stability

end Glide
end
end Landau.Sharp
