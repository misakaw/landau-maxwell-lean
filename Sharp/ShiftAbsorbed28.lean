module
public import Sharp.ShiftAbsorb28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


variable [NeZero d] {ι : Type*} [Fintype ι] {A : Cloud ι d} {K ε : ℝ}

theorem actual_logs (hd : 2 ≤ d) (hs : Standard A.start) (ht : 0 < t) :
    TagLogs A t (tagLogKernel A 0 t) := by
  have h₀ : MinDiffusion A.start 0 := ⟨le_rfl,zero_le_one,hs.diffusivity_nonneg hd⟩
  exact fun i => ⟨tagFields_of_prepared (tag_prepared hd hs h₀ ht i).1,
    CommonLinear.heat hd hs h₀ _ zero_lt_one ht⟩

/-- A concrete consequence for the actual point kernels. This uses
neither an assumed score bound nor any prescribed time evolution as
an input. It includes vanishing least diffusivity. -/
theorem absorbed (hd : 2 ≤ d) (he : 0 < ε) (hk : 0 ≤ K) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (ι : Type*) [Fintype ι] (A : Cloud ι d), Standard A.start →
      ∀ j : Fin d, (∀ i, diagonal A.start i ≤ diagonal A.start j) →
      diffusivity A.start j ≤ K * scale t →
      DifferentiableAt ℝ (cloudEnergy A j t) 1 ∧
        deriv (cloudEnergy A j t) 1 ≤
          ε * (diffusivity A.start j * scale t * tagInfo A (tagLogKernel A 0 t) j) := by
  filter_upwards [self_mem_nhdsWithin,absorb hd he hk] with t ht h
  intro ι _ A hs j hj hδ
  obtain ⟨hv,hA⟩ := (Cloud.tagged_branches hs hd zero_lt_one).mixture_flow hs hd
  exact h ι A _ hv hA hs j (Chord.hottest_min hd hs hj) hδ _ (actual_logs hd hs ht)

#print axioms actual_logs
#print axioms absorbed

end Shift

end
end Landau.Sharp
