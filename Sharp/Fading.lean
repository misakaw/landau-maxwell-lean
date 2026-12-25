module
public import Sharp.Decrease
public import Sharp.DipComparison
public import Sharp.ColdSlice
public import Sharp.SmoothCore
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


def fadingBound (d : ℕ) (t : ℝ) :=
  (d:ℝ)+offsetRoot d-decrease d * scale t^2

theorem fading_regular (hv : MomentFlow ν) (ht : 0 < t) (n : ℕ) :
    sliceValue ν n t ≤ fadingBound d t := by
  let M := flowCoeff ν (regR n) (regS n)
  let U := flowLog ν (regR n) (regS n)
  have hf := hv.smoothed (b := t) (rescaling_reg n) (le_refl 0)
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr
    (hf.rate_integrable ht.le)
  apply dip_compare ht (along M U) (rate M U) hi (fun x hx => hf.balance hx)
  apply (ae_restrict_iff' measurableSet_Icc).mp
  filter_upwards [hf.regular_ae ht.le] with x hreg
  intro hx₀ hv'
  exact dip_scalar hv.dim (cold_slice hv hx₀ n hreg) hv'

theorem fading_standard (hv : MomentFlow ν) (ht : 0 < t) :
    ScaledD ν t ≤ fadingBound d t := by
  have hs := (scale_range ht).1
  have h : scale t * (ScaledD ν t - fadingBound d t) ≤ 0 := by
    refine le_of_tendsto (scaled_limit hv ht _) (Eventually.of_forall fun n => ?_)
    exact mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr (fading_regular hv ht n))
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h hs)

theorem fading_weak (hw : Weak ν) (hn : Normalized (ν 0)) (ht : 0 < t) :
    ScaledD ν t ≤ fadingBound d t := by
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hm := P.standard_path zero_lt_one hw hP
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp ht).2]
  exact fading_standard hm ht

theorem fading_strict (hd : 2 ≤ d) (ht : 0 < t) :
    fadingBound d t < (d:ℝ)+offsetRoot d :=
  sub_lt_self _ (mul_pos (decrease_pos hd) (sq_pos_of_pos (scale_range ht).1))

#print axioms fading_regular
#print axioms fading_standard
#print axioms fading_weak
#print axioms fading_strict

end
end Landau.Sharp
