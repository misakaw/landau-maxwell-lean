module
public import Sharp.ThinWindow28
public import Sharp.PeakCompactMax28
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


variable [NeZero d] {m : ℕ} {x : Peak.Point m d} {k : ℝ}

/-- This coefficient includes the energy assigned to every vanishing
label as well as that of the visible law. -/
def delta (x : Peak.Point m d) (i : Fin d) := ((d:ℝ)-Peak.temp x i)/order d

omit [NeZero d] in
theorem delta_code (A : Cloud (Fin m) d) (i : Fin d) :
    delta (Peak.code A) i = diffusivity A.start i := by
  rw [delta,Peak.code_temp,diffusivity]

omit [NeZero d] in
theorem delta_cont (i : Fin d) : Continuous (fun x : Peak.Point m d => delta x i) := by
  unfold delta Peak.temp
  exact (continuous_const.sub (Peak.cov_cont i i)).div_const _

theorem relax (hd : 2 ≤ d) (hx : Peak.Valid x) (ht : 0 < t)
    (hh : Safe d k t) (hk : ∀ i, k*t < delta x i) :
    Peak.value x t ≤ (d:ℝ)+1 := by
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  obtain ⟨B,hs,hu⟩ := Peak.approachable_of_valid hx
  have hv := Peak.convergence hd E hs hu ht (τ := fun _ => t) tendsto_const_nhds
  apply le_of_tendsto hv
  have he : ∀ᶠ n in atTop, ∀ i, k*t < delta (Peak.code (B n)) i := by
    rw [eventually_all]
    intro i
    exact (((delta_cont i).tendsto x).comp hu).eventually (lt_mem_nhds (hk i))
  filter_upwards [he] with n hn
  obtain ⟨hξ,h₀⟩ := E.velocity_solution (hs n) hd
  apply hh _ hξ
  intro i
  rw [h₀,← delta_code]
  exact (hn i).le

theorem danger_axis (hd : 2 ≤ d) (hx : Peak.Valid x) (ht : 0 < t)
    (hh : Safe d k t) (hv : (d:ℝ)+1 < Peak.value x t) :
    ∃ i, delta x i ≤ k*t := by
  by_contra! hn
  exact hv.not_ge (relax hd hx ht hh hn)

theorem danger_label (hd : 2 ≤ d) (hx : Peak.Valid x) (ht : 0 < t)
    (hh : Safe d k t) (hv : (d:ℝ)+1 < Peak.value x t) :
    ∃ i, ∑ j ∈ Finset.univ.erase i, Peak.temp x j ≤ order d*k*t := by
  obtain ⟨i,hi⟩ := danger_axis hd hx ht hh hv
  refine ⟨i,?_⟩
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),hx.trace]
  rw [delta,div_le_iff₀ (order_pos hd)] at hi
  exact hi.trans_eq (by ring)

#print axioms relax
#print axioms danger_label

end Thin

end
end Landau.Sharp
