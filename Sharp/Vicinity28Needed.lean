module
public import Sharp.Vicinity28Wedge
public import Sharp.SharpShortTime28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

open Landau.Velocity.Walk Landau.Paper.TwoBeamAudit

namespace Three

/-- A hypothetical violating sequence concentrating on lines must be an
asymptotically sharp sequence at zero, with transverse energy of still
smaller order than the observation time in suitably chosen directions. -/
theorem violations {ι : Type*} {l : Filter ι} {τ : ι → ℝ}
    {f : ι → ℝ → Space 3 → ℝ} {w : ι → Space 3}
    (hf : ∀ i, testData (f i)) (hw : ∀ i, r2 (w i) = 1)
    (he : Tendsto (fun i => Thin.transverse (densityMeasure (f i 0)) (w i)) l (𝓝 0))
    (ht : ∀ i, 0 < τ i)
    (hh : ∀ i, 4 < ENNReal.ofReal (Real.exp (2*τ i)-1) * Paper.production (f i (τ i))) :
    Tendsto τ l (𝓝[>] (0:ℝ)) ∧
    Tendsto (fun i => Thin.actual (f i) (τ i)) l (𝓝 4) ∧
    ∃ v : ι → Space 3, (∀ i, r2 (v i) = 1) ∧
      Tendsto (fun i => Thin.transverse (densityMeasure (f i 0)) (v i) / τ i) l (𝓝 0) := by
  have hd : 2 ≤ 3 := by decide
  have hl : Tendsto τ l (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.2 ⟨?_,?_⟩,Eventually.of_forall ht⟩
    · exact fun _ ha => Eventually.of_forall fun i => ha.trans (ht i)
    intro a ha
    obtain ⟨ε,hε,H⟩ := smooth_near_line ha
    filter_upwards [he.eventually (gt_mem_nhds hε)] with i hi
    exact lt_of_not_ge fun hx => (hh i).not_ge (H _ (hf i) _ (hw i) (le_of_lt hi) _ hx)
  have hu : Tendsto (fun i => Thin.actual (f i) (τ i)) l (𝓝 ((3:ℝ)+1)) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      apply Eventually.of_forall
      intro i
      have hi := hh i
      rw [← Thin.actual_eq hd (hf i) (ht i)] at hi
      apply ha.trans
      by_contra! h
      norm_num at h
      exact hi.not_ge (by simpa using ENNReal.ofReal_le_ofReal h)
    intro b hb
    have hb' : ((3:ℕ):ℝ)+1 < b := by norm_num at hb ⊢;exact hb
    filter_upwards [hl.eventually ((sharp_short_time hd).eventually (gt_mem_nhds hb'))] with i hi
    obtain ⟨ξ,_,_,hm,_,_,_,hval⟩ := Thin.realize hd (hf i)
    rw [← hval _ (ht i)]
    exact lt_of_le_of_lt ((fixed_bound_iff hd (ht i)).mp le_rfl _ hm.toNormalizedWeak.toWeak
      (hm.normal 0 le_rfl).normalized) hi
  refine ⟨hl,by norm_num at hu; exact hu,?_⟩
  apply Thin.lines_of_gaps hd (Thin.strict_gap hd) hl hf
  norm_num at hu ⊢
  exact hu

#print axioms violations

end Three

end Dual

end
end Landau.Sharp
