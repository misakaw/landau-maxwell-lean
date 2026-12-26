module
public import Sharp.AxialScores
public import Sharp.AxialTime
public import Sharp.CooperativeBound
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Axial

structure ResidualFlow (q : ℝ) (R P Q : ℝ → ℝ) (t : ℝ) : Prop where
  cP : ContinuousOn P (Icc 0 t)
  cQ : ContinuousOn Q (Icc 0 t)
  dP : ∀ a ∈ Ioc 0 t, DifferentiableAt ℝ P a
  dQ : ∀ a ∈ Ioc 0 t, DifferentiableAt ℝ Q a
  zeroP : P 0 = 0
  zeroQ : Q 0 = 0
  first : ∀ a ∈ Ioc 0 t, deriv P a ≤ -4*P a + 2*Q a + F q (R a) (timeX a)
  second : ∀ a ∈ Ioc 0 t, deriv Q a ≤ -2*n q*Q a + 2*P a/q + G q (R a) (timeX a)

variable {P Q : ℝ → ℝ} {t J : ℝ} {Ω : Type*} [MeasurableSpace Ω]

theorem axial2_estimate (ht : 0 < t) (hb : timeX t ≤ 9/50)
    (flow : ResidualFlow 1 (fun a => r (timeX a)^8) P Q t)
    (score : ScoreData 1 (r (timeX t)^8) (r (timeX t)^6) (timeX t) (P t) (Q t) J Ω) :
    s (timeX t) / u (timeX t) * J < 3 := by
  have hm {a : ℝ} (ha : a ∈ Ioc 0 t) := row2 (timeX_pos ha.1) ((timeX_mono ha.2).trans hb)
  obtain ⟨hp,hq⟩ := cooperative_comparison (PB := fun a => P2 (timeX a))
    (QB := fun a => Q2 (timeX a)) ht (by norm_num : (1:ℝ) ≤ 1)
    (by norm_num [n] : 1 ≤ n 1) flow.cP flow.cQ
    (continuous_iff_continuousAt.mpr fun a => (derivativeP2 a).continuousAt).continuousOn
    (continuous_iff_continuousAt.mpr fun a => (derivativeQ2 a).continuousAt).continuousOn
    flow.dP flow.dQ (fun a _ => (derivativeP2 a).differentiableAt)
    (fun a _ => (derivativeQ2 a).differentiableAt) flow.first flow.second
    (fun a ha => by rw [(derivativeP2 a).deriv]; exact (hm ha).first)
    (fun a ha => by rw [(derivativeQ2 a).deriv]; exact (hm ha).second)
    (by simp [flow.zeroP,P2,timeX]) (by simp [flow.zeroQ,Q2,timeX])
  have hx := timeX_pos ht
  have hx1 : timeX t < 1 := by linarith
  obtain ⟨hC,hE,hs,_⟩ := variance2_pos hx hx1
  have hr : Row ((1:ℕ):ℝ) (r (timeX t)^8) (r (timeX t)^6) (timeX t)
      (P2 (timeX t)) (Q2 (timeX t)) (dP2 (timeX t)) (dQ2 (timeX t)) (1/4) := by
    simpa using row2 hx hb
  have h := score_estimate (by decide : 0 < (1:ℕ)) hx hx1 (by simpa using hC)
    hE hs (by norm_num : (0:ℝ) < 1/4) (by norm_num)
    hr (hp t ⟨ht.le, le_rfl⟩) (hq t ⟨ht.le, le_rfl⟩) score
  norm_num at h
  exact h

theorem axial3_estimate (ht : 0 < t) (hb : timeX t ≤ 13/50)
    (flow : ResidualFlow 2 (fun a => r (timeX a)^6) P Q t)
    (score : ScoreData 2 (r (timeX t)^6) (r (timeX t)^5) (timeX t) (P t) (Q t) J Ω) :
    s (timeX t) / u (timeX t) * J < 4 := by
  have hm {a : ℝ} (ha : a ∈ Ioc 0 t) := row3 (timeX_pos ha.1) ((timeX_mono ha.2).trans hb)
  obtain ⟨hp,hq⟩ := cooperative_comparison (PB := fun a => P3 (timeX a))
    (QB := fun a => Q3 (timeX a)) ht (by norm_num : (1:ℝ) ≤ 2)
    (by norm_num [n] : 1 ≤ n 2) flow.cP flow.cQ
    (continuous_iff_continuousAt.mpr fun a => (derivativeP3 a).continuousAt).continuousOn
    (continuous_iff_continuousAt.mpr fun a => (derivativeQ3 a).continuousAt).continuousOn
    flow.dP flow.dQ (fun a _ => (derivativeP3 a).differentiableAt)
    (fun a _ => (derivativeQ3 a).differentiableAt) flow.first flow.second
    (fun a ha => by rw [(derivativeP3 a).deriv]; exact (hm ha).first)
    (fun a ha => by rw [(derivativeQ3 a).deriv]; exact (hm ha).second)
    (by simp [flow.zeroP,P3,timeX]) (by simp [flow.zeroQ,Q3,timeX])
  have hx := timeX_pos ht
  have hx1 : timeX t < 1 := by linarith
  obtain ⟨hC,hE,hs,_⟩ := variance3_pos hx hx1
  have hr : Row ((2:ℕ):ℝ) (r (timeX t)^6) (r (timeX t)^5) (timeX t)
      (P3 (timeX t)) (Q3 (timeX t)) (dP3 (timeX t)) (dQ3 (timeX t)) (1/6) := by
    simpa using row3 hx hb
  have h := score_estimate (by decide : 0 < (2:ℕ)) hx hx1 (by simpa using hC)
    hE hs (by norm_num : (0:ℝ) < 1/6) (by norm_num)
    hr (hp t ⟨ht.le, le_rfl⟩) (hq t ⟨ht.le, le_rfl⟩) score
  norm_num at h
  exact h

end Axial

end
end Landau.Sharp
