module

public import Landau.BVTranslation

@[expose] public section

/-! Uniform translation bounds are stable under L¹ approximation. -/

namespace Landau.Velocity.LocalLimit
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000

variable {d : ℕ} {C B R ε : ℝ} {f g u : Space d → ℝ}


def gap (f g : Space d → ℝ) := ∫ x, |f x-g x|
def ShiftBound (f : Space d → ℝ) (C : ℝ) :=
  ∀ y, (∫ x, |f (x+y) - f x|) ≤ C*‖y‖

def Approximated (f : Space d → ℝ) (C : ℝ) :=
  ∃ F : ℕ → Space d → ℝ, (∀ n, BVBound (F n) C) ∧
    Tendsto (fun n => gap (F n) f) atTop (𝓝 0)

theorem gap_comm (f g : Space d → ℝ) : gap f g = gap g f := by
  simp only [gap,abs_sub_comm (f _) (g _)]

theorem gap_nonneg (f g : Space d → ℝ) : 0 ≤ gap f g := integral_nonneg (fun _ => abs_nonneg _)

theorem gap_triangle (hf : Integrable f) (hg : Integrable g) (hu : Integrable u) :
    gap f u ≤ gap f g + gap g u := by
  rw [gap,gap,gap,← integral_add (hf.sub' hg).abs (hg.sub' hu).abs]
  exact integral_mono (hf.sub' hu).abs ((hf.sub' hg).abs.add (hg.sub' hu).abs)
    (fun _ => abs_sub_le _ _ _)

theorem gap_translate (f g : Space d → ℝ) (y : Space d) :
    gap (fun x => f (x+y)) (fun x => g (x+y)) = gap f g :=
  integral_add_right_eq_self (fun v => |f v-g v|) y

theorem shift_approx (hf : Integrable f) (hg : BVBound g C) (y : Space d) :
    (∫ x, |f (x+y)-f x|) ≤ gap g f + d*C*‖y‖ + gap g f := by
  have hu := hg.integrable.comp_add_right y
  refine (gap_triangle (hf.comp_add_right y) hu hf).trans ?_
  rw [add_assoc,gap_translate,gap_comm f g]
  exact add_le_add le_rfl ((gap_triangle hu hg.integrable hf).trans
    (add_le_add (hg.translate y) le_rfl))

theorem Approximated.shift (h : Approximated f C) (hf : Density f) :
    ShiftBound f (d*|C|) := by
  obtain ⟨F,hF,ht⟩ := h
  intro y
  have hu := (ht.add_const (d*C*‖y‖)).add ht
  rw [zero_add,add_zero] at hu
  exact (ge_of_tendsto hu (Eventually.of_forall fun n => shift_approx hf.integrable (hF n) y)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self C) (Nat.cast_nonneg _))
      (norm_nonneg y))

theorem power_of_approx (hd : 2 ≤ d) (C : ℝ) :
    ∃ p L : ℝ, 1 < p ∧ 0 ≤ L ∧ ∀ f : Space d → ℝ,
      Density f → Approximated f C → PowerControl f p L := by
  obtain ⟨p,L,hp,hl,hu⟩ := BVBound.uniform_power hd C
  refine ⟨p,L,hp.symm.lt,hl,fun f hf ha => ?_⟩
  obtain ⟨F,hF,ht⟩ := ha
  exact PowerControl.of_L1 hf hp.symm.nonneg hl (fun n => (hF n).toDensity)
    (fun n => hu _ (hF n)) ht

end
end Landau.Velocity.LocalLimit
