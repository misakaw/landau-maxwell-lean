module
public import Sharp.Minimum
public import Sharp.ScoreSpread
public import Sharp.TravelIdentity
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open Landau.Dynamics
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {ν : Curve d} {r s a b t : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y Z : Ω → Space d}

variable {U : Channel d → Ω → ℝ} {V : Ω → Space d}

theorem spread_vanishes (hv : MomentFlow ν) (ht : 0 < t)
    (hy : MeasurePreserving Y P (ν t)) (hu : WeakScores P Y U)
    (hc : scoreCost P (prescribed (ν 0) t) 1 U = dissipationAt ν t + d)
    (i : Fin d) :
    Tendsto (fun n => spread P (ν t) U n (.inl i)) atTop (𝓝 0) := by
  have hm := hv.normal t ht.le
  have hd := hv.dim
  have := hm.prob
  obtain ⟨hf,he,_,hfin⟩ := hv.regular (static_estimate hd) ht
  have ha : ν t ≪ volume := by rw [he]; exact density_ac _
  have hp := hm.weights_pos hd ha (.inl i)
  let w := diffusivity (ν t) i
  have hw : 0 < w := hp
  have hl : Tendsto (fun n => smoothedProduction (ν t) (regR n) (regS n))
      atTop (𝓝 (dissipationAt ν t)) := by
    refine (hf.regProd_limit (he ▸ hm) hd hfin).congr fun n => ?_
    rw [regProd,← he]
  rw [← hv.prescribed_eq ht.le] at hc
  have hlim := ((scoreCost_limit P (diffusivity (ν t)) U).sub
    (hl.add_const (d:ℝ))).div_const w
  rw [hc,sub_self,zero_div] at hlim
  apply squeeze_zero (fun n => spread_nonneg hm hy hu n (.inl i)) _ hlim
  intro n
  rw [← spread_sum (μ := ν t) (P := P) (U := U) n, le_div_iff₀ hw,mul_comm]
  let W := weights (smoothedCoeff (diffusivity (ν t)) (regR n) (regS n)) (order d)
  have hr := (rescaling_reg n).1
  have hs := (rescaling_reg n).2.1
  have hpos (c) : 0 ≤ W c := by
    rcases c with j|⟨j,k⟩
    · exact add_nonneg (mul_nonneg (sq_nonneg _) (hm.diffusivity_nonneg hd j)) hs.le
    exact div_nonneg zero_le_one (mul_nonneg (by norm_num) (order_pos hd).le)
  have hW : w ≤ W (.inl i) / scaling (regR n) (.inl i)^2 := by
    change w ≤ (regR n^2*w+regS n)/regR n^2
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact le_add_of_nonneg_right hs.le
  exact (mul_le_mul_of_nonneg_right hW (spread_nonneg hm hy hu n (.inl i))).trans
    (Finset.single_le_sum (f := fun c => W c / scaling (regR n) c ^ 2 * spread P (ν t) U n c)
      (fun c _ => mul_nonneg (div_nonneg (hpos c) (sq_nonneg _)) (spread_nonneg hm hy hu n c))
      (Finset.mem_univ _))

end
end Landau.Sharp
