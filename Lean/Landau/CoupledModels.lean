module

public import Landau.PhysicalFields
public import Landau.AtomConditional

@[expose] public section

/-! L² convergence on the same probability space at all scaled times.
The mean-square bound is uniform in time (we do not interchange
the time supremum and expectation). -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable [NeZero d] {U V : Model d} {C ε : ℝ}

theorem Experiment.coupled_bound (E : Experiment d)
    (hu : U.start = 0) (hv : V.start = 0) (h : U.sys.Near V.sys C ε)
    (hg : U.sys.Growth C 1) (he : 0 ≤ ε) (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (fun w => r2 (E.path U t w - E.path V t w)) E.P ∧
      (∫ w, r2 (E.path U t w - E.path V t w) ∂E.P) ≤ Real.exp (4+3*C)*ε := by
  let F (r : Records d) := r2 (U.value t r - V.value t r)
  have hf : Cylinder F :=
    ((U.cylinder t).sub (V.cylinder t)).comp (T := r2) smooth_r2.continuous
  refine E.bound_const hf (fun _ => r2_nonneg _) (Eventually.of_forall fun n => ?_)
  let Y (w : Seed d) := (U.approx n t w,V.approx n t w)
  have hy : Past (tick n t) Y := (U.past n t).pair (V.past n t)
  have hm : (toss d).map Y = coupling U.sys V.sys (mesh 1 n) (tick n t) := by
    unfold Y Model.approx
    rw [hu,hv]
    exact sample_coupling _ _ _ _
  have hh := (h.penalty_bound hg he (mesh_pos zero_lt_one n).le (mesh_one n)
    ((tick_lower n ht.1).trans ht.2)).2
  rw [← hm,integral_map hy.meas.aemeasurable (penalty_cont ε).aestronglyMeasurable] at hh
  have hi := (hy.comp fun z => r2 (z.1-z.2)).int
  refine ⟨hi,(integral_mono hi (hy.comp (penalty ε)).int ?_).trans hh⟩
  intro w
  exact le_add_of_nonneg_right (mul_nonneg he (weight_pos _).le)

theorem Experiment.coupled_limit (E : Experiment d) (F : ℝ → Model d)
    (hf : Parametric fun h => (F h).sys) (hz : ∀ h, (F h).start = 0) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1,
      Integrable (fun w => r2 (E.path (F h) t w - E.path (F 0) t w)) E.P ∧
      (∫ w, r2 (E.path (F h) t w - E.path (F 0) t w) ∂E.P) < ε := by
  obtain ⟨C,hp,hc⟩ := hf.local_control
  let η := ε/2/Real.exp (4+3*(8*C))
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [hf.near hc hη,Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with u hu hh
  intro t ht
  have hg := hf.growth hp hc (show u ∈ Icc (0:ℝ) 1 from ⟨hh.1.le,hh.2.le⟩)
  have hb := E.coupled_bound (hz u) (hz 0) hu hg hη.le ht
  exact ⟨hb.1,hb.2.trans_lt (by
    unfold η
    rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
    exact half_lt_self he)⟩

end
end Landau.Velocity.Walk

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]


variable [NeZero d]

theorem local_limit (E : Experiment d) (μ : Measure (Space d)) (z : Space d)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1,
      Integrable (fun w => r2 (E.path (localModel μ z h) t w -
        E.path (localModel μ z 0) t w)) E.P ∧
      (∫ w, r2 (E.path (localModel μ z h) t w - E.path (localModel μ z 0) t w) ∂E.P) < ε :=
  E.coupled_limit (localModel μ z) (parametric μ z) (fun _ => rfl) he

theorem local_component (E : Experiment d) (μ : Measure (Space d)) (z : Space d) (h : ℝ) :
    E.P.map (fun w => fromAtom μ z h (E.path (localModel μ z h) 1 w)) =
      component μ h z := by
  rw [component,← local_law E,Measure.map_map (fromAtom_smooth μ z h).continuous.measurable
    (E.path_meas _ _)]
  rfl

theorem Cloud.marginal (E : Experiment d) {A : Cloud ι d} (hs : Standard A.start)
    (hd : 2 ≤ d) (hh : h ∈ Ioc (0:ℝ) 1) :
    evolution A.start h h = A.combine (fun i => E.P.map (fun w =>
      fromAtom A.start (A.z i) h (E.path (localModel A.start (A.z i) h) 1 w))) := by
  simp_rw [local_component E,Cloud.evolution_eq hs hd hh]

end
end Landau.Velocity.Atom
