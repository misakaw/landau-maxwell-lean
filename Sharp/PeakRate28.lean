module
public import Sharp.PeakAttain28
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


variable [NeZero d]

/-- The one-sided derivative dominates the original production on a
finite cloud, with no need to assume continuity of the latter. -/
theorem code_lower (hd : 2 ≤ d) (E : Experiment d) (hs : Standard A.start) (ht : 0 < t) :
    ScaledD (E.pathLaw A.start) t ≤ value (code A) t := by
  have hx : Approachable (code A) := ⟨fun _ => A,fun _ => hs,tendsto_const_nhds⟩
  apply ge_of_tendsto (value_limit hd hx ht)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with a hat ha
  change a < t at hat
  change 0 < a at ha
  have he (s : ℝ) (hs' : 0 < s) : entropyAt (lawAt (code A)) s =
      entropyAt (E.pathLaw A.start) s := by
    rw [entropyAt,entropyAt,lawAt_code hd E hs hs']
  rw [quotient,he a ha,he t ht,le_div_iff₀ (sub_pos.mpr hat),ScaledD]
  have hv := (E.velocity_solution hs hd).1
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
    (Moving.budget_drop hv ha hat) (exp_pos ht).le)

theorem short_ceiling (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Ioc (0:ℝ) η, ∀ (m : ℕ) (x : Point m d), Approachable x →
      value x t ≤ (d:ℝ)+1+ε := by
  obtain ⟨η,hη,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((sharp_short_time hd).eventually (gt_mem_nhds (lt_add_of_pos_right ((d:ℝ)+1) hε)))
  refine ⟨η,hη,?_⟩
  intro t ht m x hx
  apply value_upper hd hx ht.1
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.1)]
    with a hat ha
  exact le_of_lt (hh (show a ∈ Ioc (0:ℝ) η from ⟨ha,(show a < t from hat).le.trans ht.2⟩))

/-- Every fixed positive excess admits a time floor independent of
the support size, location, weights and initial temperature. -/
theorem separated (hd : 2 ≤ d) {K : ℝ} (hk : (d:ℝ)+1 < K) :
    ∃ η : ℝ, 0 < η ∧ ∀ (m : ℕ) (x : Point m d), Approachable x →
      ∀ t, 0 < t → K ≤ value x t → η < t := by
  obtain ⟨η,hη,h⟩ := short_ceiling hd (half_pos (sub_pos.mpr hk))
  refine ⟨η,hη,?_⟩
  intro m x hx t ht hv
  by_contra! hn
  linarith only [h t ⟨ht,hn⟩ m x hx,hv,hk]

#print axioms code_lower
#print axioms short_ceiling

end Peak

end
end Landau.Sharp
