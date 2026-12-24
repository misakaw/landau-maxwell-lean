module

public import Landau.AtomicLimits
public import Landau.EntropyIdentity
public import Landau.JointDensity

@[expose] public section

/-! Positive-time entropy balance and the two atomic limits for every
normalized weak measure solution, without any coordinate restriction. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

open Atom Dynamics

theorem Weak.entropy_integrable (h : Weak ν) (hS : StaticEstimate d)
    (h₀ : Normalized (ν 0)) (ht : 0 < t) : Integrable (entropyIntegrand (canonicalDensity (ν t))) := by
  obtain ⟨P,_,hp,hP⟩ := h₀.axes
  obtain ⟨hf,he,_⟩ := h.regular_normalized hS h₀ ht
  have hi := (P.standard_path zero_lt_one h hP).entropy_integrable_positive hS ht
  have hj := P.integrable_comp (hi.congr (Similarity.entropy_ae hp hf he))
  simpa only [P.symm_act] using hj

theorem Weak.entropy_balance (h : Weak ν) (hS : StaticEstimate d) (h₀ : Normalized (ν 0)) :
    IntegratedLoss (entropyAt ν) (dissipationAt ν) := by
  obtain ⟨P,_,hp,hP⟩ := h₀.axes
  exact h.loss_in_original_frame hS h₀ hp
    (fun {_ _} ha hab => (P.standard_path zero_lt_one h hP).entropy_balance_positive hS ha hab)

theorem Weak.entropy_derivative (h : Weak ν) (hS : StaticEstimate d)
    (h₀ : Normalized (ν 0)) {s : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    AbsolutelyContinuousOnInterval (entropyAt ν) s t ∧
      ∀ᵐ x ∂volume.restrict (Icc s t), HasDerivAt (entropyAt ν) (-dissipationAt ν x) x := by
  have hi : IntervalIntegrable (fun t => -dissipationAt ν t) volume s t :=
    ((h.production_antitone hS h₀).mono (show Set.uIcc s t ⊆ Ioi 0 by
      rw [uIcc_of_le hst]; exact fun _ hx => hs.trans_le hx.1)).intervalIntegrable.neg
  have hb (x : ℝ) (hx : x ∈ Icc s t) :
      entropyAt ν x - entropyAt ν s = ∫ u in s..x, -dissipationAt ν u := by
    rcases hx.1.eq_or_lt with he|hl
    · simp [he]
    rw [intervalIntegral.integral_of_le hl.le,← integral_Icc_eq_integral_Ioc,integral_neg,
      ← h.entropy_balance hS h₀ hs hl,neg_sub]
  obtain ⟨ha,hd⟩ := balance_derivative hst _ _ hi hb
  refine ⟨ha,?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hd,ha.ae_differentiableAt] with x hx hx' hxt
  rw [← hx hxt]
  exact (hx' (by rwa [uIcc_of_le hst])).hasDerivAt

variable {ι : Type*} [Fintype ι] {A : Cloud ι d}

theorem Weak.atomic (h : Weak ν) (hS : StaticEstimate d) (hs : Normalized A.start)
    (he : ν 0 = A.start) : AtomicLimits ν A :=
  Cloud.limits_of_balance h hS hs he (h.entropy_balance hS (he.symm ▸ hs))

theorem Atom.Cloud.solution (hs : Normalized A.start) (hd : 2 ≤ d) (hS : StaticEstimate d) :
    ∃ ν : Curve d, Weak ν ∧ ν 0 = A.start ∧
      (∀ ξ, Weak ξ → ξ 0 = A.start → EqOn ν ξ (Ici 0)) ∧
      Measurable (Function.uncurry (ballDensity ν)) ∧
      (∀ t, 0 < t → Density (ballDensity ν t) ∧ ν t = densityMeasure (ballDensity ν t)) ∧
      AtomicLimits ν A := by
  obtain ⟨ν,h,he,hu⟩ := hs.wellPosed hd
  obtain ⟨hm,hr⟩ := h.regular_joint hS (he.symm ▸ hs)
  exact ⟨ν,h,he,hu,hm,fun t ht => ⟨(hr t ht).1,(hr t ht).2.1⟩,h.atomic hS hs he⟩

end
end Landau.Velocity
