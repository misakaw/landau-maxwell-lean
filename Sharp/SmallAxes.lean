module
public import Sharp.ChordRank
public import Sharp.SmallCharge
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Small

variable {e : Fin d} {δ : ℝ}

def upper (d : ℕ) (e : Fin d) (δ t : ℝ) (i : Fin d) :=
  if i = e then 1/bandClock d δ t else 2/Chord.upperWidth d t

theorem upper_majorizes (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (hδ : MinDiffusion μ δ) (he : diffusivity μ e = δ) (i : Fin d) :
    chordInfo μ δ ((d:ℝ)/order d) t i ≤ upper d e δ t i := by
  have ha := bandClock_pos_of_pos hd hδ.1 hδ.2.1 ht
  have hb := Chord.upper_pos hd ht
  have hq : 1 ≤ order d := by
    unfold order
    linarith only [show (2:ℝ) ≤ d by exact_mod_cast hd]
  unfold upper
  split
  · next hi =>
    subst i
    rw [le_div_iff₀ ha,mul_comm,Chord.hottest_identity hd hδ he ht]
    exact sub_le_self _ (div_nonneg (mul_nonneg (sub_nonneg.mpr hδ.2.1)
      (Chord.angular_gap hd ht.le).1) hb.le)
  next hi =>
    rw [le_div_iff₀ hb,mul_comm]
    have hf : 0 ≤ fisherClock d t := by
      have := thermalFactor_pos d t
      have := relaxationRate_pos hd
      exact (show 0 ≤ relaxationRate d*t^2*thermalFactor d t by positivity).trans
        (Chord.fisher_floor hd ht.le)
    have h' := order_pos hd
    exact (Chord.hottest_cold hd hs hδ he ht hi).trans (sub_le_self _
      (mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 2*order d)).mpr
        (by linarith only [hq]))) (div_nonneg hf ha.le)))

theorem hot_diff (hd : 2 ≤ d) (he : diffusivity μ e = δ) :
    diagonal μ e = (d:ℝ)-order d*δ := by
  rw [← he,diffusivity,mul_div_cancel₀ _ (order_pos hd).ne',sub_sub_cancel]

theorem cold_diff (hd : 2 ≤ d) (hs : Standard μ) (he : diffusivity μ e = δ)
    {i : Fin d} (hi : i ≠ e) : diagonal μ i ≤ order d*δ := by
  rw [← he,diffusivity,mul_div_cancel₀ _ (order_pos hd).ne']
  exact pair_trace hs hi

#print axioms upper_majorizes

end Small

end
end Landau.Sharp
