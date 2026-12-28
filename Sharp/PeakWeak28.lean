module
public import Sharp.PeakBranch28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Peak

open Landau.Velocity.Atom Landau.Dynamics

variable {m : ℕ} {A : Cloud (Fin m) d}


variable [NeZero d] {x : Point m d} {u : ℕ → Point m d} {φ : Space d → ℝ}

theorem pairing_law (hx : Valid x) (t : ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    pairing (lawAt x t) φ = ∑ k, x.1 k * pairing (branch x t k) φ := by
  have hi (k : Fin m) : Integrable φ (branch x t k) :=
    hφ.integrable_of_hasCompactSupport hc
  rw [pairing,lawAt,integral_finsetSum_measure
    (μ := fun i => ENNReal.ofReal (x.1 i) • branch x t i)
    (fun i _ => (hi i).smul_measure ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_smul_measure,ENNReal.toReal_ofReal (hx.nonneg i),smul_eq_mul]
    rfl

theorem weighted_limit (hu : Tendsto u atTop (𝓝 x)) (hx : Valid x) (ht : 0 < t)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (k : Fin m) :
    Tendsto (fun n => (u n).1 k * pairing (branch (u n) t k) φ) atTop
      (𝓝 (x.1 k * pairing (branch x t k) φ)) := by
  have hm := mass_limit hu k
  rcases (hx.nonneg k).eq_or_lt with h|h
  · rw [← h,zero_mul]
    rw [← h] at hm
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hφ
    have hl : Tendsto (fun n => ‖(u n).1 k‖ * C) atTop (𝓝 0) := by
      simpa only [norm_zero,zero_mul] using hm.norm.mul_const C
    apply squeeze_zero_norm' _ hl
    filter_upwards with n
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa only [probReal_univ,mul_one,pairing] using norm_integral_le_of_norm_le_const
      (μ := branch (u n) t k) (f := φ) (ae_of_all _ hC)
  · exact hm.mul (branch_limit hu ht h hφ hc)

theorem weak_limit (hu : Tendsto u atTop (𝓝 x)) (hv : ∀ n, Valid (u n)) (ht : 0 < t)
    (φ : Space d → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => pairing (lawAt (u n) t) φ) atTop (𝓝 (pairing (lawAt x t) φ)) := by
  have hx := valid_limit hu hv
  rw [pairing_law hx t hφ hc]
  apply Tendsto.congr' _ (tendsto_finsetSum _ fun k _ => weighted_limit hu hx ht hφ hc k)
  exact Eventually.of_forall fun n => (pairing_law (hv n) t hφ hc).symm

#print axioms weak_limit

end Peak

end
end Landau.Sharp
