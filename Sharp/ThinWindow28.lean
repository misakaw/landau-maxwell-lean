module
public import Sharp.SmallPriceCutoff28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Thin

open Landau.Dynamics Landau.Velocity.Atom


/-- The lower bound on the least diffusivity is measured in units of t. -/
def Safe (d : ℕ) (k t : ℝ) : Prop :=
  ∀ ν : Curve d, MomentFlow ν → (∀ i, k*t ≤ diffusivity (ν 0) i) →
    ScaledD ν t ≤ (d:ℝ)+1

def region (d : ℕ) (t : ℝ) : Set ℝ :=
  insert 1 {k | 0 < k ∧ ∀ s ∈ Ioc (0:ℝ) t, Safe d k s}

def width (d : ℕ) (t : ℝ) := t + sInf (region d t)

theorem lower (d : ℕ) (t : ℝ) : 0 ∈ lowerBounds (region d t) := by
  rintro k (h|h)
  · exact h.symm ▸ zero_le_one
  exact h.1.le

theorem width_pos (d : ℕ) (ht : 0 < t) : 0 < width d t :=
  add_pos_of_pos_of_nonneg ht (le_csInf ⟨1,Or.inl rfl⟩ (lower d t))

theorem width_mono (d : ℕ) : StrictMono (width d) := by
  intro a b hab
  have h : region d b ⊆ region d a := by
    rintro k (h|h)
    · exact Or.inl h
    exact Or.inr ⟨h.1,fun s hs => h.2 s ⟨hs.1,hs.2.trans hab.le⟩⟩
  exact add_lt_add_of_lt_of_le hab
    (le_csInf ⟨1,Or.inl rfl⟩ fun _ hk => csInf_le ⟨0,lower d a⟩ (h hk))

theorem shrink (h : ∀ k : ℝ, 0 < k → ∀ᶠ t in 𝓝[>] (0:ℝ), Safe d k t) :
    Tendsto (width d) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < width d t := by
    filter_upwards [self_mem_nhdsWithin] with t ht using width_pos d ht
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.2 ⟨fun c hc =>
    hp.mono (fun _ ht => hc.trans ht),?_⟩,hp⟩
  intro c hc
  obtain ⟨η,hη,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (h (c/2) (half_pos hc))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hc))] with t ht ht'
  have hmem : c/2 ∈ region d t :=
    Or.inr ⟨half_pos hc,fun s hs => hh (show s ∈ Ioc (0:ℝ) η from ⟨hs.1,hs.2.trans ht.le⟩)⟩
  exact (add_lt_add_of_lt_of_le ht' (csInf_le ⟨0,lower d t⟩ hmem)).trans_eq (add_halves c)

theorem safe_width (h : ∀ᶠ t in 𝓝[>] (0:ℝ), Safe d 1 t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Safe d (width d t) t := by
  filter_upwards [self_mem_nhdsWithin,h] with t ht hh
  change 0 < t at ht
  have hi : sInf (region d t) < width d t := lt_add_of_pos_left _ ht
  obtain ⟨k,hk,hkt⟩ := exists_lt_of_csInf_lt (show (region d t).Nonempty from ⟨1,Or.inl rfl⟩) hi
  have hu : Safe d k t := by
    rcases hk with rfl|hk
    · exact hh
    exact hk.2 t ⟨ht,le_rfl⟩
  exact fun ν hv hl => hu ν hv (fun i => (mul_le_mul_of_nonneg_right hkt.le ht.le).trans (hl i))

#print axioms shrink
#print axioms safe_width

end Thin

end
end Landau.Sharp
