module
public import Sharp.ProfileSource
public import Sharp.PolynomialPass
public import Sharp.AxisPass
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


theorem profile_from_axes (hv : MomentFlow ν) (ht : 0 < t)
    (hδ : 0 < δ) (h : AxisDominance ν δ) :
    ScaledD ν t ≤ (d:ℝ)+lead d δ*scale t-bend d δ*scale t^2 := by
  have hd := hv.dim
  let A := lead d δ
  let B := bend d δ
  have ht₀ := (scale_range ht).1
  apply le_of_mul_le_mul_left _ ht₀
  have hh : scale t*(ScaledD ν t-(d:ℝ)) ≤ polynomialBarrier A B t := by
    apply le_of_tendsto_of_tendsto' (scaled_limit hv ht (d:ℝ)) tendsto_const_nhds
    intro n
    let M := flowCoeff ν (regR n) (regS n)
    let U := flowLog ν (regR n) (regS n)
    let C := (d:ℝ)
    have hf := hv.smoothed (b := t) (rescaling_reg n) (le_refl 0)
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr
      (hf.rate_integrable ht.le)
    have hw : scaledGap C (along M U) t - polynomialBarrier A B t ≤
        scaledGap C (along M U) 0 - polynomialBarrier A B 0 := by
      apply polynomial_pass ht.le (along M U) (rate M U) hi (fun x hx => hf.balance hx)
      apply (ae_restrict_iff' measurableSet_Icc).mp
      filter_upwards [hf.regular_ae ht.le,(volume.restrict (Icc 0 t)).ae_ne 0,ae_restrict_mem measurableSet_Icc] with x hreg hne hx
      have := hf.probability x hx
      have hx₀ := lt_of_le_of_ne hx.1 (Ne.symm hne)
      have hp := source_from_axes hv hx₀ n hreg hδ.le (h x hx₀ n)
      exact hp.trans (add_le_add_right (source_chord hd hx₀ hδ) _)
    have hzero : scaledGap C (along M U) 0 - polynomialBarrier A B 0 = 0 := by
      simp [scaledGap,polynomialBarrier,scale]
    rw [hzero] at hw
    exact sub_nonpos.mp hw
  unfold polynomialBarrier A B at hh
  linarith only [hh]

theorem all_from_profile (hv : MomentFlow ν) (ht : 0 < t)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (h : AxisDominance ν δ)
    (he : 9*((d:ℝ)/order d)^2 ≤ 16*δ-(8/3)*δ^2) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  have hd := hv.dim
  have hp := profile_le_one (x := scale t) (bend_pos hd hδ hδ')
    (chord_discriminant hd hδ he)
  linarith only [hp,profile_from_axes hv ht hδ h]

def firstWidth (d : ℕ) (t : ℝ) := 3/2*((d:ℝ)/order d)^2 * scale t

theorem firstWidth_pos (hd : 2 ≤ d) (ht : 0 < t) : 0 < firstWidth d t := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq := order_pos hd
  have hs := (scale_range ht).1
  unfold firstWidth
  positivity

theorem first_from_profile (hv : MomentFlow ν) (ht : 0 < t)
    (hδ : firstWidth d t ≤ δ) (hδ' : δ ≤ 1) (h : AxisDominance ν δ) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  have hp := (firstWidth_pos hv.dim ht).trans_le hδ
  have hb := mul_nonneg (bend_pos hv.dim hp hδ').le (sq_nonneg (scale t))
  have ha : lead d δ * scale t ≤ 1 := by
    rw [show lead d δ * scale t = firstWidth d t / δ by unfold lead firstWidth;ring]
    exact (div_le_iff₀ hp).mpr (by rwa [one_mul])
  linarith only [ha,hb,profile_from_axes hv ht hp h]

#print axioms profile_from_axes
#print axioms all_from_profile
#print axioms first_from_profile

end
end Landau.Sharp
