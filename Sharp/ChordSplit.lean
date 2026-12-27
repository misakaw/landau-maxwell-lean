module
public import Sharp.ChordCold
public import Sharp.Dominant
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

variable {δ : ℝ} {e : Fin d}

theorem hottest_cold (hd : 2 ≤ d) (hs : Standard μ) (hδ : MinDiffusion μ δ)
    (he : diffusivity μ e = δ) (ht : 0 < t) {i : Fin d} (hi : i ≠ e) :
    upperWidth d t * chordInfo μ δ ((d:ℝ)/order d) t i ≤
      2-(1-1/(2*order d))*(fisherClock d t / bandClock d δ t) := by
  apply cold_bound hd hδ ht
  rw [← he,diffusivity,mul_div_cancel₀ _ (order_pos hd).ne']
  exact pair_trace hs hi

theorem hottest_identity (hd : 2 ≤ d) (hδ : MinDiffusion μ δ)
    (he : diffusivity μ e = δ) (ht : 0 < t) :
    bandClock d δ t * chordInfo μ δ ((d:ℝ)/order d) t e =
      1 - (1-δ)*(driftWidth d t-angularWidth d t)/upperWidth d t := by
  have ha := bandClock_pos_of_pos hd hδ.1 hδ.2.1 ht
  have hb := upper_pos hd ht
  have hx : meanWidth μ t e = bandClock d δ t + (1-δ)*(driftWidth d t-angularWidth d t) := by
    rw [band_expansion,meanWidth,offset,he]
    unfold driftWidth
    ring
  change bandClock d δ t * ((bandClock d δ t + upperWidth d t -
    meanWidth μ t e) / (bandClock d δ t * upperWidth d t)) = _
  rw [hx]
  field_simp
  ring

theorem cold_sum_eq (hd : 2 ≤ d) (hs : Standard μ) (hδ : MinDiffusion μ δ)
    (he : diffusivity μ e = δ) (ht : 0 < t) :
    upperWidth d t * ∑ i ∈ Finset.univ.erase e, chordInfo μ δ ((d:ℝ)/order d) t i =
      order d + (driftWidth d t-angularWidth d t + angularWidth d t*δ)/bandClock d δ t := by
  have h := order_pos hd
  have ha := bandClock_pos_of_pos hd hδ.1 hδ.2.1 ht
  have hc : ((Finset.univ.erase e).card:ℝ) = order d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ e),Finset.card_univ,Fintype.card_fin,
      Nat.cast_sub (by omega),Nat.cast_one,order]
  have hu : ∑ i ∈ Finset.univ.erase e, diagonal μ i = order d * δ := by
    have h' := Finset.add_sum_erase Finset.univ (diagonal μ) (Finset.mem_univ e)
    rw [hs.trace] at h'
    rw [← he,diffusivity,mul_div_cancel₀ _ h.ne']
    linarith only [h']
  have hx := Finset.sum_congr (s₁ := Finset.univ.erase e) rfl
    (fun i _ => cold_identity hd hδ ht i)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_add_distrib,← Finset.mul_sum,hu] at hx
  simp only [Finset.sum_const,nsmul_eq_mul,hc,mul_one] at hx
  apply (mul_left_cancel₀ h.ne')
  rw [mul_add,← mul_div_assoc,← sub_eq_iff_eq_add',eq_div_iff ha.ne']
  linear_combination hx

theorem cold_sum_le (hd : 2 ≤ d) (hs : Standard μ) (hδ : MinDiffusion μ δ)
    (he : diffusivity μ e = δ) (ht : 0 < t) :
    upperWidth d t * ∑ i ∈ Finset.univ.erase e, chordInfo μ δ ((d:ℝ)/order d) t i ≤
      order d + 1 - fisherClock d t/(2*bandClock d δ t) := by
  rw [cold_sum_eq hd hs hδ he ht]
  have ha := bandClock_pos_of_pos hd hδ.1 hδ.2.1 ht
  have hx : fisherClock d t/(2*bandClock d δ t) = (fisherClock d t/2)/bandClock d δ t := by ring
  rw [hx,add_sub_assoc,add_le_add_iff_left,le_sub_iff_add_le]
  have h := angular_gap hd ht.le
  have h' := mul_le_mul_of_nonneg_right (sub_nonneg.mp h.1) hδ.1
  rw [← add_div,div_le_iff₀ ha]
  linarith only [h.2,h',band_expansion d δ t]

#print axioms hottest_identity
#print axioms cold_sum_le

end Chord

end
end Landau.Sharp
