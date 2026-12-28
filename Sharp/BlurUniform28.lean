module
public import Sharp.BlurCone28
public import Sharp.ThinCap28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur.Plane

open Landau.Dynamics Landau.Velocity.Atom

variable {u δ c B : ℝ} {η : Measure (Space 2)} {j i : Fin 2}


def ScoreControl (t : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (A : Cloud ι 2), Standard A.start → ∀ j,
    diffusivity A.start j ≤ scale t/10000 → ScoreBounds A j t

theorem small_scale : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t ≤ 1/2 ∧ scale t ≤ 1/1000 := by
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2000))] with t ht hk
  change t < 1/2000 at hk
  exact ⟨ht,by linarith,by linarith [Shift.scale_top t]⟩

theorem dominant (ht : 0 < t) (hs : Standard η) (hd : diffusivity η j ≤ scale t/10000) :
    ∀ i, diagonal η i ≤ diagonal η j := by
  apply Chord.dominant_max hs
  rw [temp_two rfl]
  norm_num
  linarith [(scale_range ht).2]

/-- The strict margin is uniform in the number and positions of labels,
even for exactly zero diffusion along a coordinate. -/
theorem finite_cone :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ScoreControl t → ReferenceBounds t →
      ∀ (ι : Type) [Fintype ι] (A : Cloud ι 2) (ξ : Curve 2), MomentFlow ξ →
        ξ 0 = A.start → Standard A.start → ∀ j, diffusivity A.start j ≤ scale t/10000 →
        ScaledD ξ t + 2/25*(Real.exp (2*t)-1) ≤ 3 := by
  obtain ⟨E,_,_,_⟩ := universal_realization (d:=2) le_rfl
  filter_upwards [small_scale, Shift.absorbed (d:=2) le_rfl
    (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) ≤ 1 by norm_num)] with t hs ha
  intro hI hb ι _ A ξ hn he hp j hd
  obtain ⟨ht,ht',hu⟩ := hs
  have hv := (ha ι A hp j (dominant ht hp hd) (by linarith [(scale_range ht).1])).2
  have hh : 999/1000 ≤ Real.exp (-2*t) := by rw [scale] at hu;linarith
  exact scale_cap ht rfl (cone E ht ht' hn he hp rfl hh hd hv hb (hI ι A hp j hd))

#print axioms finite_cone

end Blur.Plane

end
end Landau.Sharp
