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

theorem square_gap (ha : Integrable f) (hb : Integrable g) (hu : Integrable w)
    (hat : gap f w ≤ a) (hbt : gap g w ≤ a) : gap f g ≤ 2*a := by
  rw [gap_comm] at hbt
  exact (gap_triangle ha hu hb).trans ((add_le_add hat hbt).trans_eq (two_mul a).symm)

theorem step_gap (hf : Regular k f p 1 3) (hg : Regular k g q 1 3)
    (ht : 0 < t) :
    gap (derivMass f p) (derivMass g q) ≤ 2*t+2*gap f g/t := by
  have ha := remainder hf.int hf.deriv hf.nonneg zero_le_one hf.unit hf.center ht (hf.support t ht)
  have hb := remainder hg.int hg.deriv hg.nonneg zero_le_one hg.unit hg.center ht (hg.support t ht)
  rw [gap_comm] at hb
  linarith only [gap_triangle hf.deriv (step_int hf.int k t) hg.deriv,
    gap_triangle (step_int hf.int k t) (step_int hg.int k t) hg.deriv,ha,hb,
    step_stability hf.int hg.int k ht]

/-- Control the first derivative in L1 directly between two indices.
No differentiability of the limit measure is imposed. -/
theorem gaps (hg : Density g) (hl : Tendsto (fun i => gap (F i) g) atTop (𝓝 0))
    (hr : ∀ᶠ i in atTop, Regular k (F i) (P i) 1 3) (ha : 0 < a) :
    ∀ᶠ i in atTop, ∀ᶠ j in atTop, gap (F i) (F j) ≤ a ∧
      gap (derivMass (F i) (P i)) (derivMass (F j) (P j)) ≤ a := by
  let t := a/4
  have ht : 0 < t := by unfold t; positivity
  let b := min (a/2) (a*t/8)
  have hh := hl.eventually (gt_mem_nhds (show 0 < b by unfold b; positivity))
  filter_upwards [hr,hh] with i hi hi'
  filter_upwards [hr,hh] with j hj hj'
  have hx := square_gap hi.int hj.int hg.1 hi'.le hj'.le
  refine ⟨by linarith only [hx,show b ≤ a/2 from min_le_left _ _],
    (step_gap hi hj ht).trans ?_⟩
  rw [← le_sub_iff_add_le',div_le_iff₀ ht]
  have h : b ≤ a*t/8 := min_le_right _ _
  have he : 2*t = a/2 := by unfold t; ring
  rw [he]
  linarith only [hx,h]

#print axioms gaps

end Pearl
end
end Landau.Sharp
