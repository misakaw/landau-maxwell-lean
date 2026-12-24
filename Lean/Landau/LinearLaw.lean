module

public import Landau.MeasureUniqueness
public import Landau.IsotropicPath

@[expose] public section

/-!
# Prescribed diffusivity and its linear weak problem

This interface separates construction of solutions for a deterministic
diffusion matrix from the covariance consistency calculation.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {U V R : Path d} {M N : ℝ → Fin d → ℝ} {t b r s : ℝ}

variable {ν : Curve d} {μ : Measure (Space d)}

def relaxationRate (d : ℕ) := 4*(d:ℝ)/order d
def thermalFactor (d : ℕ) (t : ℝ) := Real.exp (-(relaxationRate d)*t)
def prescribed (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :=
  1 + thermalFactor d t * (diffusivity μ i - 1)

structure LinearLaw (M : ℝ → Fin d → ℝ) (ν : Curve d) : Prop where
  dim : 2 ≤ d
  prob : ∀ t, 0 ≤ t → IsProbabilityMeasure (ν t)
  second : ∀ t, 0 ≤ t → SecondMoments (ν t)
  bounded : ∀ b : ℝ, 0 ≤ b → ∃ C : ℝ, ∀ t ∈ Icc 0 b, (∫ v, r2 v ∂ν t) ≤ C
  cont : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
    ContinuousOn (fun t => pairing (ν t) φ) (Ici 0)
  equation : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    TimeEquation (fun t => pairing (ν t) φ)
      (fun t => pairing (ν t) (backward (M t) φ))

theorem relaxationRate_pos (hd : 2 ≤ d) : 0 < relaxationRate d := by
  have hq := order_pos hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  unfold relaxationRate
  positivity

theorem thermalFactor_pos (d : ℕ) (t : ℝ) : 0 < thermalFactor d t := Real.exp_pos _

theorem thermalFactor_le (hd : 2 ≤ d) (ht : 0 ≤ t) : thermalFactor d t ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (relaxationRate_pos hd).le) ht)

@[fun_prop] theorem prescribed_cont (μ : Measure (Space d)) (i : Fin d) :
    Continuous (fun t => prescribed μ t i) := by unfold prescribed thermalFactor; fun_prop

@[simp] theorem prescribed_zero (μ : Measure (Space d)) : prescribed μ 0 = diffusivity μ := by
  funext i
  simp [prescribed,thermalFactor]

theorem prescribed_derivative (μ : Measure (Space d)) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun z => prescribed μ z i) (driftRate (prescribed μ t) (order d) i) t := by
  have hh := ((((hasDerivAt_id' t).const_mul (-(relaxationRate d))).exp).mul_const
    (diffusivity μ i - 1)).const_add 1
  apply HasDerivAt.congr_deriv hh
  unfold driftRate prescribed thermalFactor relaxationRate
  ring

theorem Standard.prescribed_allowed (h : Standard μ) (hd : 2 ≤ d)
    (ht : 0 ≤ t) : Allowed (prescribed μ t) := by
  constructor
  · intro i
    unfold prescribed
    nlinarith [thermalFactor_le hd ht,mul_nonneg (thermalFactor_pos d t).le
      (h.diffusivity_nonneg hd i)]
  · simp only [prescribed,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
      h.sum_diffusivity hd,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,sub_self,mul_zero,add_zero]

theorem LinearLaw.self_consistent (h : LinearLaw (prescribed (ν 0)) ν)
    (hs : ∀ t, 0 ≤ t → Standard (ν t))
    (he : ∀ t, 0 ≤ t → diffusivity (ν t) = prescribed (ν 0) t) : MomentFlow ν := by
  have hw : Weak ν := by
    refine ⟨h.dim,fun t ht => by let _ := h.prob t ht; infer_instance,h.second,h.bounded,
      h.cont,?_,?_⟩
    · exact fun _ hφ hc t ht => (hs t ht).collision_absolute hφ hc
    · intro φ hφ hc
      apply (h.equation φ hφ hc).congr_on (fun _ _ => rfl)
      intro t ht
      rw [(hs _ ht).collision_eq h.dim hφ ((hs _ ht).collision_absolute hφ hc),he _ ht]
  refine ⟨⟨hw,hs⟩,?_,?_⟩
  · exact fun i => (prescribed_cont _ i).continuousOn.congr
      (fun t ht => congrFun (he t ht) i)
  · intro i t ht
    rw [he t ht.le]
    apply (prescribed_derivative _ _ _).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact congrFun (he _ (le_of_lt hu)) i

end
end Landau.Velocity
