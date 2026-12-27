module
public import Sharp.ChordSplit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

/-- A hottest initial coordinate always supplies an admissible lower
diffusion. In particular this includes the exactly degenerate case. -/
theorem hottest_min (hd : 2 ≤ d) (hs : Standard μ) {e : Fin d}
    (he : ∀ i, diagonal μ i ≤ diagonal μ e) :
    MinDiffusion μ (diffusivity μ e) := by
  have h := order_pos hd
  have hs' : 1 ≤ diagonal μ e := by
    have hv := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
    rw [hs.trace,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
    have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
    exact (mul_le_mul_iff_right₀ hd').mp (by simpa only [mul_one] using hv)
  refine ⟨hs.diffusivity_nonneg hd e, (div_le_iff₀ h).mpr ?_,fun i =>
    div_le_div_of_nonneg_right (sub_le_sub_left (he i) _) h.le⟩
  unfold order
  linarith only [hs']

theorem dominant_max (hs : Standard μ) {e : Fin d} (he : (d:ℝ)/2 < diagonal μ e) :
    ∀ i, diagonal μ i ≤ diagonal μ e := by
  intro i
  by_cases h : i = e
  · rw [h]
  linarith only [he,pair_trace hs h]

theorem rank_zero (hd : 2 ≤ d) (hs : Standard μ) {e : Fin d} (he : diagonal μ e = d)
    {i : Fin d} (hi : i ≠ e) : diagonal μ i = 0 ∧ diffusivity μ e = 0 ∧
    MinDiffusion μ 0 := by
  have h := pair_trace hs hi
  rw [he,sub_self] at h
  exact ⟨h.antisymm (hs.diag_nonneg i),by rw [diffusivity,he,sub_self,zero_div],
    le_rfl,zero_le_one,hs.diffusivity_nonneg hd⟩

#print axioms hottest_min
#print axioms rank_zero

end Chord

end
end Landau.Sharp
