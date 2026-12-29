module
public import Sharp.TriEntropy28Labels
public import Sharp.TriEntropy28Facing
public import Sharp.TriPulse28Clock
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Velocity.Walk
open Landau.Angular Landau.Sharp.Dual Landau.Sharp.Dual.Prompt
open TriMoment TriMoment.Rotation
variable {ι : Type} [Fintype ι] {A : Cloud ι 3} {μ : Measure (Space 3)}
variable {s t l δ η : ℝ}

/-- The finite entropy comparisons below need only these weighted moments.
No individual restriction is imposed on the label velocities. -/
structure Data (p : ι → ℝ) (v : ι → Tag) (t s l η : ℝ) : Prop where
  window : Pivot.Window t s l
  small : s ≤ 77/1521
  time : TriPulse.instant (Rotation.root s) = t
  fraction : l ≤ 1/4
  split : |η| ≤ s*l/2
  wt : ∀ i, 0 ≤ p i
  tot : ∑ i, p i = 1
  axis : ∑ i, p i * (v i).axis ≤ 1
  mass : ∑ i, p i * (v i).L = l

theorem facing_data (hA : Standard A.start) (ht : 0 < t)
    (hs : Boost.inside t (diffusivity A.start 0)) :
    Data A.p (fun i => identify (Pivot.scale t) (A.z i)) t (Pivot.scale t)
      (diffusivity A.start 0 / Pivot.scale t) (asym A.start) := by
  have hp := Pivot.scale_pos ht
  refine ⟨Pivot.window ht hs,(TriPulse.exact_width ht hs).2,TriPulse.instant_root t,
    Pivot.lambda_bound ht hs,?_,fun i => (A.positive i).le,A.total,?_,tag_mass hA hp⟩
  · rw [mul_div_cancel₀ _ hp.ne']
    exact asym_bound hA
  rw [tag_axis]
  exact sub_le_self _ (div_nonneg (mul_nonneg (by norm_num)
    (hA.diffusivity_nonneg (by decide) _)) (by norm_num))

variable {p : ι → ℝ} {v : ι → Tag} {u : ℝ}

namespace Data

theorem left (h : Data p v t s l η) : s ∈ Ioc (0:ℝ) (77/1521) :=
  ⟨h.window.pos,h.small⟩

theorem factor (h : Data p v t s l η) : l ∈ Icc (0:ℝ) (1/4) :=
  ⟨h.window.low,h.fraction⟩

theorem interval (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s) :
    u ∈ Ioc (0:ℝ) (77/1521) := ⟨hu.1,hu.2.trans h.small⟩

theorem deficit (h : Data p v t s l η) (hu : u ∈ Icc (0:ℝ) s) :
    u*l ∈ Icc (0:ℝ) (1/200) :=
  ⟨mul_nonneg hu.1 h.window.low,(mul_le_mul_of_nonneg_right hu.2 h.window.low).trans h.window.width⟩

theorem proper (h : Data p v t s l η) :
    Admissible (Rotation.root s) (s*l) η :=
  ⟨(grid_root h.left).band,h.deficit (right_mem_Icc.mpr h.window.pos.le),h.split⟩

theorem moving (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s) :
    Admissible (Rotation.root u) (u*l) 0 := by
  have hh := h.deficit (Ioc_subset_Icc_self hu)
  exact ⟨(grid_root (h.interval hu)).band,hh,by rw [abs_zero];exact div_nonneg hh.1 (by norm_num)⟩

end Data

#print axioms facing_data
#print axioms Data.moving

end TriEntropy
end
end Landau.Sharp
