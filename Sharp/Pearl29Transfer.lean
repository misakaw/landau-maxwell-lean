module
public import Sharp.Pearl29Uniform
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

theorem bounded_deriv (hf : Integrable f) (hw : Continuous w)
    (hb : ∀ x, |w x| ≤ B) : Integrable (derivMass f w) := by
  refine (hf.abs.mul_const B).mono'
    (hf.aestronglyMeasurable.mul hw.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,derivMass,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)

theorem bounded_gap (hf : Integrable f) (hg : Integrable g)
    (hw : Continuous w) (hb : ∀ x, |w x| ≤ B) :
    gap (derivMass f w) (derivMass g w) ≤ gap f g*B := by
  unfold gap
  rw [← integral_mul_const]
  apply integral_mono ((bounded_deriv hf hw hb).sub' (bounded_deriv hg hw hb)).abs
    ((hf.sub' hg).abs.mul_const B)
  intro x
  simp only [derivMass,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)

theorem transfer (hg : Density g) (hl : Tendsto (fun i => gap (F i) g) atTop (𝓝 0))
    (hr : ∀ᶠ i in atTop, Regular k (F i) (P i) 1 3)
    (hz : Continuous z) (hm : ∀ᶠ i in atTop, Bound (Glide.quad (F i) z) M)
    (hw : Continuous w) (hb : ∀ x, |w x| ≤ B)
    (ha : 0 < a) (he : Bound (loss g w z) (a/3)) :
    ∀ᶠ i in atTop, Bound (loss (F i) w z) a := by
  obtain ⟨K,b,hk,hb',hh⟩ := budget (B^4) M ha
  have ht : Tendsto (fun i => gap (F i) g*B) atTop (𝓝 0) := by simpa using hl.mul_const B
  filter_upwards [hr,hm,hl.eventually (gt_mem_nhds hb'),ht.eventually (gt_mem_nhds hb')]
      with i hf hm' hl' ht'
  have hd : AEStronglyMeasurable (loss (F i) w z) :=
    hf.int.aestronglyMeasurable.mul ((hw.sub hz).pow 2).aestronglyMeasurable
  exact (loss_bound hk hf.int hg.1 hf.nonneg hg.2 (bounded_deriv hf.int hw hb)
    (bounded_deriv hg.1 hw hb) hd he (bounded_four hf hw hb) hm').weaken
      (hh _ _ ((bounded_gap hf.int hg.1 hw hb).trans ht'.le) hl'.le)

#print axioms transfer

end Pearl
end
end Landau.Sharp
