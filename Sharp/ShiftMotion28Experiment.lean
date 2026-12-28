module
public import Sharp.ShiftMotion28Bridge
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {d : ℕ}

namespace Shift
open Chord Chord.Shift

def frameDisturbance (μ : Measure (Space d)) (t : ℝ) (v : Space d)
    (r : Records d) : Space d :=
  evalFrame ((residual_affine μ).readFrame t r) v -
    evalFrame ((residual_affine μ).readFrame t r) 0 - v

def frameDisturbanceMoment (μ : Measure (Space d)) (t : ℝ) (v : Space d)
    (r : Records d) : ℝ := (r2 (frameDisturbance μ t v r))^3

theorem frameDisturbance_cylinder (μ : Measure (Space d)) (t : ℝ) (v : Space d) :
    Cylinder (frameDisturbance μ t v) := by
  let ha := residual_affine μ
  have hin : Cylinder (fun r : Records d => (ha.readFrame t r,(v,(0:Space d)))) :=
    (ha.frame_cylinder t).pair ((Cylinder.const v).pair (Cylinder.const (0:Space d)))
  have hcont : Continuous (fun p : Frame d × (Space d × Space d) =>
      evalFrame p.1 p.2.1 - evalFrame p.1 p.2.2-v) := by
    have h₁ : Continuous (fun p : Frame d × (Space d × Space d) => evalFrame p.1 p.2.1) :=
      evalFrame_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have h₂ : Continuous (fun p : Frame d × (Space d × Space d) => evalFrame p.1 p.2.2) :=
      evalFrame_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    exact (h₁.sub h₂).sub continuous_const
  change Cylinder (fun r : Records d =>
    evalFrame (ha.readFrame t r) v - evalFrame (ha.readFrame t r) 0-v)
  exact hin.comp hcont

theorem frameDisturbanceMoment_cylinder (μ : Measure (Space d)) (t : ℝ) (v : Space d) :
    Cylinder (frameDisturbanceMoment μ t v) :=
  (frameDisturbance_cylinder μ t v).comp
    (T := fun x => (r2 x)^3) (smooth_r2.continuous.pow 3)

theorem disturbance_sixth_moment_bound [NeZero d] (hd : 2 ≤ d)
    (E : Experiment d) (μ : Measure (Space d)) (v : Space d) (hv : r2 v ≤ 1)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∫ p, (r2 (disturbance E μ t v p))^3 ∂E.P) ≤
      32*(d:ℝ)^3*(15*(d:ℝ)^3*(4*(count d/order d)*Real.exp (gainRate d))^3+64)*t^3 := by
  let F := frameDisturbanceMoment μ t v
  let K := 32*(d:ℝ)^3*(15*(d:ℝ)^3*(4*(count d/order d)*Real.exp (gainRate d))^3+64)
  have hF : Cylinder F := frameDisturbanceMoment_cylinder μ t v
  have hnon : ∀ r, 0 ≤ F r := fun r => by
    dsimp [F,frameDisturbanceMoment]
    exact pow_nonneg (r2_nonneg _) _
  have hrecord (n : ℕ) : Measurable (record n : Seed d → Records d) := by
    refine Measurable.of_eval fun p => ?_
    exact ((p.1.past n p.2.1).comp (fun z => z p.2.2)).meas
  have hn : ∀ᶠ n in refineNat, 1 ≤ n :=
    refine_le (eventually_ge_atTop 1)
  have hb : ∀ᶠ n in refineNat,
      Integrable (fun w => F (record n w)) (toss d) ∧
        (∫ w, F (record n w) ∂toss d) ≤ K*t^3 := by
    filter_upwards [hn] with n hn
    let N := n+1
    let k := tick n t
    let δ := mesh 1 n
    let Bn := (2*(gain d δ^k+1))^3
    have hN : 2 ≤ N := by dsimp [N]; omega
    have hk : k ≤ N := by
      dsimp [k,N]
      calc
        tick n t ≤ tick n 1 := tick_mono n ht1
        _ = n+1 := by simpa [tick] using grid_end zero_lt_one n
    have hkt : (k:ℝ)/(N:ℝ) ≤ t := by
      have hl := tick_lower n ht0
      have hmesh : mesh 1 n = 1/((n:ℝ)+1) := by
        change 1 * Landau.Velocity.scale n = _
        rw [Landau.Velocity.scale]
        norm_num
      rw [hmesh] at hl
      dsimp [k,N]
      simpa [div_eq_mul_inv,mul_comm,add_comm,add_left_comm,add_assoc] using hl
    have hsample := sampled_maxwell_displacement_sixth_bound hd
      (tagResidual μ 0) (tagResidual_cont μ 0) t ht0 ht1 N k hN hk hkt v hv
    have hfinite : (fun w : Seed d => F (record n w)) =
        (fun w => (r2 (((maxwellSystem (tagResidual μ 0) (tagResidual_cont μ 0)).sample δ v k w)-
          (maxwellSystem (tagResidual μ 0) (tagResidual_cont μ 0)).sample δ 0 k w-v))^3) := by
      funext w
      simp [F,frameDisturbanceMoment,frameDisturbance,
        System.Affine.frame_sample,tagResidualSystem,δ,k]
    have hmeas : Measurable (fun w : Seed d => F (record n w)) :=
      hF.measurable.comp (hrecord n)
    have hbound : ∀ w, ‖F (record n w)‖ ≤ Bn := by
      intro w
      rw [Real.norm_eq_abs,abs_of_nonneg (hnon _),congrFun hfinite w]
      have hs := maxwell_sample_diff (tagResidual μ 0) (tagResidual_cont μ 0)
        δ v 0 k w
      have hs' : (maxwellSystem (tagResidual μ 0) (tagResidual_cont μ 0)).sample δ v k w -
          (maxwellSystem (tagResidual μ 0) (tagResidual_cont μ 0)).sample δ 0 k w-v =
          run δ (finiteHistory k w) v-v := by
        simpa [Chord.Shift.run_sub] using congrArg (fun z : Space d => z-v) hs
      rw [hs']
      have hδ0 : 0 ≤ δ := (mesh_pos zero_lt_one n).le
      have hδ1 : δ ≤ 1 := by
        simpa [δ,mesh] using Landau.Velocity.scale_le n
      have hrun := run_r2_le hd δ hδ0 hδ1 (finiteHistory k w) v
      rw [finiteHistory_length] at hrun
      have hgain0 : 0 ≤ gain d δ ^ k :=
        pow_nonneg (le_trans (by norm_num) (gain_ge hd hδ0)) _
      have hrun' : r2 (run δ (finiteHistory k w) v) ≤ gain d δ ^ k :=
        hrun.trans (mul_le_of_le_one_right hgain0 hv)
      have hdiff : r2 (run δ (finiteHistory k w) v-v) ≤
          2*(gain d δ^k+1) := by
        calc
          r2 (run δ (finiteHistory k w) v-v) ≤
              2*(r2 (run δ (finiteHistory k w) v)+r2 v) := r2_diff _ _
          _ ≤ 2*(gain d δ^k+1) := by
              gcongr
      have hpowdiff := pow_le_pow_left₀ (r2_nonneg _) hdiff 3
      calc
        (r2 (run δ (finiteHistory k w) v-v))^3 ≤
            (2*(gain d δ^k+1))^3 := hpowdiff
        _ = Bn := rfl
    refine ⟨(Integrable.of_bound hmeas.aestronglyMeasurable Bn (ae_of_all _ hbound)),?_⟩
    rw [hfinite]
    simpa [K,δ,N,mesh,Landau.Velocity.scale] using hsample
  have hres := E.bound_const hF hnon hb
  simpa [F,frameDisturbanceMoment,frameDisturbance,disturbance,source,Experiment.flow,
    residual_affine,tagResidualSystem] using hres.2

theorem disturbance_ae_bounded [NeZero d] (hd : 2 ≤ d)
    (E : Experiment d) (μ : Measure (Space d)) (v : Space d) (hv : r2 v ≤ 1)
    (t : ℝ) (ht1 : t ≤ 1) :
    ∃ B : ℝ, ∀ᵐ p ∂E.P, r2 (disturbance E μ t v p) ≤ B := by
  let B := 2*(Real.exp (gainRate d)+1)
  let G : Records d → ℝ := fun r => max (r2 (frameDisturbance μ t v r)-B) 0
  have hG : Cylinder G :=
    (frameDisturbance_cylinder μ t v).comp
      (T := fun x => max (r2 x-B) 0)
      ((smooth_r2.continuous.sub continuous_const).max continuous_const)
  have hGnon : ∀ r, 0 ≤ G r := fun r => le_max_right _ _
  have hrecord (n : ℕ) : Measurable (record n : Seed d → Records d) := by
    refine Measurable.of_eval fun p => ?_
    exact ((p.1.past n p.2.1).comp (fun z => z p.2.2)).meas
  have hn : ∀ᶠ n in refineNat, 1 ≤ n := refine_le (eventually_ge_atTop 1)
  have hb : ∀ᶠ n in refineNat,
      Integrable (fun w => G (record n w)) (toss d) ∧
        (∫ w, G (record n w) ∂toss d) ≤ 0 := by
    filter_upwards [hn] with n hn
    let N := n+1
    let k := tick n t
    let δ := mesh 1 n
    have hN : 2 ≤ N := by dsimp [N]; omega
    have hk : k ≤ N := by
      dsimp [k,N]
      calc
        tick n t ≤ tick n 1 := tick_mono n ht1
        _ = n+1 := by simpa [tick] using grid_end zero_lt_one n
    have hδ0 : 0 ≤ δ := (mesh_pos zero_lt_one n).le
    have hδ1 : δ ≤ 1 := by simpa [δ,mesh] using Landau.Velocity.scale_le n
    have hNh : (N:ℝ)*δ = 1 := by
      dsimp [N,δ,mesh]
      rw [Landau.Velocity.scale]
      push_cast
      field_simp
    have hbase : gain d δ ≤ Real.exp (gainRate d*δ) := by
      simpa [gain,add_comm,mul_comm] using Real.add_one_le_exp (gainRate d*δ)
    have hpow := pow_le_pow_left₀
      (le_trans (by norm_num) (gain_ge hd hδ0)) hbase N
    rw [← Real.exp_natCast_mul] at hpow
    have htime : (N:ℝ)*(gainRate d*δ) ≤ gainRate d := by
      calc
        (N:ℝ)*(gainRate d*δ) = gainRate d*((N:ℝ)*δ) := by ring
        _ ≤ gainRate d := by rw [hNh]; simp
    have hpowN : gain d δ^N ≤ Real.exp (gainRate d) :=
      hpow.trans (Real.exp_le_exp.mpr htime)
    have hpowk : gain d δ^k ≤ gain d δ^N :=
      pow_le_pow_right₀ (gain_ge hd hδ0) (Nat.cast_le.mpr hk)
    have hfinite : (fun w : Seed d => G (record n w)) = (fun _ => 0) := by
      funext w
      have hs := maxwell_sample_diff (tagResidual μ 0) (tagResidual_cont μ 0) δ v 0 k w
      have hs' : (maxwellSystem (tagResidual μ 0) (tagResidual_cont μ 0)).sample δ v k w -
          (maxwellSystem (tagResidual μ 0) (tagResidual_cont μ 0)).sample δ 0 k w-v =
          run δ (finiteHistory k w) v-v := by
        simpa [Chord.Shift.run_sub] using congrArg (fun z : Space d => z-v) hs
      have hr := run_r2_le hd δ hδ0 hδ1 (finiteHistory k w) v
      rw [finiteHistory_length] at hr
      have hrun : r2 (run δ (finiteHistory k w) v) ≤ Real.exp (gainRate d) := by
        calc
          r2 (run δ (finiteHistory k w) v) ≤ gain d δ^k*r2 v := hr
          _ ≤ Real.exp (gainRate d)*r2 v :=
            mul_le_mul_of_nonneg_right (hpowk.trans hpowN) (r2_nonneg v)
          _ ≤ Real.exp (gainRate d) := mul_le_of_le_one_right (Real.exp_nonneg _) hv
      have hdiff : r2 (run δ (finiteHistory k w) v-v) ≤ B := by
        calc
          r2 (run δ (finiteHistory k w) v-v) ≤
              2*(r2 (run δ (finiteHistory k w) v)+r2 v) := r2_diff _ _
          _ ≤ B := by dsimp [B]; nlinarith only [hrun,hv,Real.exp_nonneg (gainRate d)]
      have hdist : frameDisturbance μ t v (record n w) =
          (maxwellSystem (tagResidual μ 0) (tagResidual_cont μ 0)).sample δ v k w -
            (maxwellSystem (tagResidual μ 0) (tagResidual_cont μ 0)).sample δ 0 k w-v := by
        simp [frameDisturbance, System.Affine.frame_sample,tagResidualSystem,
          δ,k]
      rw [show G (record n w) =
        max (r2 (frameDisturbance μ t v (record n w))-B) 0 by rfl,hdist,hs']
      have hsub : r2 (run δ (finiteHistory k w) v-v)-B ≤ 0 := sub_nonpos.mpr hdiff
      simp [max_eq_right_iff.mpr hsub]
    refine ⟨by simp [hfinite],?_⟩
    simp [hfinite]
  have hres := E.bound_const hG hGnon hb
  have hz : (∫ p, G (E.obs p) ∂E.P) = 0 := by
    apply le_antisymm hres.2
    exact integral_nonneg (fun p => hGnon _)
  have hzero : ∀ᵐ p ∂E.P, G (E.obs p)=0 :=
    (integral_eq_zero_iff_of_nonneg (fun p => hGnon _) hres.1).mp hz
  refine ⟨B,?_⟩
  filter_upwards [hzero] with p hp
  have hsub : r2 (frameDisturbance μ t v (E.obs p))-B ≤ 0 :=
    (max_eq_right_iff.mp hp)
  have hle : r2 (frameDisturbance μ t v (E.obs p)) ≤ B := sub_nonpos.mp hsub
  simpa [frameDisturbance,disturbance,source,Experiment.flow,residual_affine,
    tagResidualSystem] using hle

theorem response_quota [NeZero d] (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (E : Experiment d) (μ : Measure (Space d))
      (v : Space d), r2 v ≤ 1 → ∀ t, 0 < t → t ≤ 1 →
      (∫ p, (r2 (disturbance E μ t v p))^3 ∂E.P) ≤ K*t^3 ∧
      ∃ B : ℝ, ∀ᵐ p ∂E.P, r2 (disturbance E μ t v p) ≤ B := by
  let K := 32*(d:ℝ)^3*(15*(d:ℝ)^3*(4*(count d/order d)*Real.exp (gainRate d))^3+64)
  have hK : 0 ≤ K := by
    have hd0 : 0 ≤ (d:ℝ) := by positivity
    have hc : 0 ≤ count d/order d := div_nonneg (count_nonneg d) (order_pos hd).le
    have he : 0 ≤ Real.exp (gainRate d) := Real.exp_nonneg _
    dsimp [K]
    positivity
  refine ⟨K,hK,?_⟩
  intro E μ v hv t ht ht1
  refine ⟨disturbance_sixth_moment_bound hd E μ v hv t ht.le ht1, ?_⟩
  exact disturbance_ae_bounded hd E μ v hv t ht1

end Shift
end
end Landau.Sharp
