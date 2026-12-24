module

public import Landau.WalkAffine

@[expose] public section

/-! Linear growth and uniform small perturbations for all channels at once. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000



variable {d : ℕ} {S : ℝ → System d} {B ε : ℝ}

def entry (S : ℝ → System d) : Option (Channel d) → Family d
  | none => fun h _ => (S h).drift
  | some a => fun h => (S h).noise a

structure Parametric (S : ℝ → System d) : Prop where
  drift : AffineFamily (fun h _ => (S h).drift)
  noise : ∀ a, AffineFamily (fun h => (S h).noise a)

theorem Parametric.entry_affine (h : Parametric S) (a : Option (Channel d)) :
    AffineFamily (entry S a) := by
  cases a with
  | none => exact h.drift
  | some a => exact h.noise a

def LocalControl (S : ℝ → System d) (B : ℝ) : Prop :=
  ∀ a : Option (Channel d), ∀ u ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
    ‖x‖ ≤ 1 → r2 (entry S a u t x) ≤ B

theorem Parametric.local_control (h : Parametric S) :
    ∃ B : ℝ, 0 ≤ B ∧ LocalControl S B := by
  choose C hC hb using fun a => (h.entry_affine a).local_bound
  refine ⟨∑ a, C a,Finset.sum_nonneg (fun i _ => hC i),fun a u hu t ht x hx => ?_⟩
  exact (hb a u hu t ht x hx).trans
    (Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_univ a))

theorem Parametric.growth (h : Parametric S) (hp : 0 ≤ B)
    (hc : LocalControl S B) {u : ℝ} (hu : u ∈ Icc 0 1) : (S u).Growth (8*B) 1 :=
  ⟨by positivity,
    (h.drift.affine u 0).growth (hc none u hu 0 ⟨le_rfl,zero_le_one⟩),
    fun a t ht => ((h.noise a).affine u t).growth (hc (some a) u hu t ht)⟩

structure System.Near (U V : System d) (C ε : ℝ) : Prop where
  drift : ∀ x y, r2 (U.drift x - V.drift y) ≤ C * r2 (x-y) + ε * weight x
  noise : ∀ a, ∀ t ∈ Icc 0 1, ∀ x y,
    r2 (U.noise a t x - V.noise a t y) ≤ C * r2 (x-y) + ε * weight x

theorem Parametric.near (h : Parametric S) (hc : LocalControl S B) (he : 0 < ε) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), (S u).Near (S 0) (8*B) ε := by
  have hl : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ a : Option (Channel d), ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
      ‖x‖ ≤ 1 → r2 (entry S a u t x - entry S a 0 t x) ≤ ε/16 :=
    eventually_all.mpr (fun a => (h.entry_affine a).local_limit (by positivity))
  filter_upwards [hl] with u hu
  have hb (a : Option (Channel d)) (t : ℝ) (ht : t ∈ Icc 0 1) (x y : Space d) :
      r2 (entry S a u t x - entry S a 0 t y) ≤ 8 * B * r2 (x-y) + ε * weight x := by
    have hf := (h.entry_affine a).affine
    have hx := ((hf u t).sub (hf 0 t)).growth (hu a t ht) x
    have hy := (hf 0 t).lip (hc a 0 ⟨le_rfl,zero_le_one⟩ t ht) x y
    have hz := r2_triangle (entry S a u t x - entry S a 0 t x)
      (entry S a 0 t x - entry S a 0 t y)
    rw [sub_add_sub_cancel] at hz
    linarith only [hx,hy,hz]
  exact ⟨hb none 0 ⟨le_rfl,zero_le_one⟩,fun a => hb (some a)⟩

end
end Landau.Velocity.Walk
