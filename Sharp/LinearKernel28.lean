module
public import Sharp.LinearTight28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace CommonLinear

open Landau.Dynamics Landau.Velocity.Atom

variable {M : ℝ → Fin d → ℝ} {x : Space d} {f : Space d → ℝ} {C : ℝ}
    {ξ : Curve d}

theorem derivative (h : LinearLaw M ν) (hf : Translated x r f)
    (hm : ∀ i, ContinuousOn (fun t => M t i) (Ici 0)) (ha : ∀ t, 0 ≤ t → Allowed (M t))
    (ht : 0 < t) :
    HasDerivAt (fun u => pairing (ν u) f) (pairing (ν t) (Velocity.backward (M t) f)) t := by
  obtain ⟨B,hB⟩ := hf.bound_clip
  have hc (n : ℕ) := h.cont _ (clip_smooth n hf.smooth).continuous (clip_compact n f)
  have he (n : ℕ) := h.equation _ (clip_smooth n hf.smooth) (clip_compact n f)
  refine time_limit (C := B) hc ((backward_cont h hf hm).mono Ioi_subset_Ici_self)
    he ?_ ?_ ?_ ht
  · intro n u hu
    let _ := h.prob u hu
    apply le_trans (norm_integral_le_of_norm_le (integrable_const B)
      (ae_of_all _ (hB _ (ha u hu) n)))
    simp
  · intro u hu
    obtain ⟨_,_,hb⟩ := hf.bounded
    exact (cut_limit h hf.smooth.continuous hb hu).tendsto_at ⟨hu,le_rfl⟩
  · intro u hu
    let _ := h.prob u hu
    exact hf.limit_backward_pair (ha u hu)

theorem evolution (h : LinearLaw M ν) (hm : ∀ i, ContinuousOn (fun t => M t i) (Ici 0))
    (ha : ∀ t, 0 ≤ t → Allowed (M t)) (hr : 0 < r) (hs : 0 < s) :
    Evolves (fun t => smoothedCoeff (M t) r s) (flowDensity ν r s) := by
  intro x t ht
  let _ := h.prob t ht.le
  have hk := derivative h (Translated.kernel_test x hr hs) hm ha ht
  rw [pairing_kernel _ _ _ _ h.dim hs] at hk
  exact hk

theorem allowed {m : Fin d → ℝ} (ha : Allowed m) (hrs : Rescaling r s) :
    Allowed (smoothedCoeff m r s) := by
  refine ⟨fun i => add_nonneg (mul_nonneg (sq_nonneg _) (ha.nonneg i)) hrs.2.1.le,?_⟩
  simp only [smoothedCoeff,Finset.sum_add_distrib,← Finset.mul_sum,ha.trace,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ = (d:ℝ)*(r^2+s) := by ring
    _ = _ := by rw [hrs.2.2,mul_one]

#print axioms evolution

end CommonLinear

end
end Landau.Sharp
