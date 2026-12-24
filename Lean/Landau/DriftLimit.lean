module

public import Landau.SquareLimit

@[expose] public section

/-! Ordinary integration of the drift on [0,T], with L² convergence of
left sums over all sufficiently fine deterministic partitions. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {F : ℝ → Ω → Space d} {T r C : ℝ} {π : ℕ → ℝ} {N : ℕ}

def timePart (F : ℝ → Ω → Space d) (T : ℝ) (w : Ω) :=
  ∫ t in (0:ℝ)..T, F t w

def timeSums (F : ℝ → Ω → Space d) : Sums d Ω := fun π N w =>
  ∑ i ∈ Finset.range N, (π (i+1)-π i) • F (π i) w

def extendTime (F : ℝ → Ω → Space d) (t : ℝ) := F (max t 0)

omit [MeasurableSpace Ω] in
theorem extendTime_cont (hc : ∀ w, ContinuousOn (fun u => F u w) (Ici 0)) (w : Ω) :
    Continuous (fun u => extendTime F u w) :=
  (hc w).comp_continuous (continuous_id.max continuous_const) (fun t => (show (0:ℝ) ≤ max t 0 from le_max_right _ _))

omit [MeasurableSpace Ω] in
theorem timePart_eq (ht : 0 ≤ T) (w : Ω) : timePart (extendTime F) T w = timePart F T w := by
  unfold timePart
  apply intervalIntegral.integral_congr
  intro t ht'
  rw [uIcc_of_le ht] at ht'
  exact congrFun (congrArg F (max_eq_left ht'.1)) w

omit [MeasurableSpace Ω] in
theorem timeSums_eq (hp : Partition π N T r) (w : Ω) :
    timeSums (extendTime F) π N w = timeSums F π N w := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [extendTime,max_eq_left (hp.inside (Finset.mem_range.mp hi).le).1]

theorem IncrementControl.extend (h : IncrementControl P F C T) :
    IncrementControl P (extendTime F) C T := by
  refine ⟨h.nonneg,fun s t hs hst ht => ?_⟩
  simp only [extendTime,max_eq_left hs,max_eq_left (hs.trans hst)]
  exact h.increments s t hs hst ht

theorem timePart_meas (hm : ∀ t, Measurable (F t))
    (hc : ∀ w, ContinuousOn (fun u => F u w) (Ici 0)) (ht : 0 ≤ T) :
    Measurable (timePart F T) := by
  have he : timePart F T = timePart (extendTime F) T := (funext (timePart_eq ht)).symm
  have hj := measurable_uncurry_of_continuous_of_measurable
    (u := extendTime F) (extendTime_cont hc) (fun t => hm _)
  rw [he]
  unfold timePart
  simp only [intervalIntegral.integral_of_le ht]
  exact hj.stronglyMeasurable.integral_prod_left.measurable

theorem timeSums_meas (hm : ∀ t, Measurable (F t)) (π : ℕ → ℝ) (N : ℕ) :
    Measurable (timeSums F π N) :=
  Finset.measurable_sum _ fun i _ => (measurable_const (a := π (i+1)-π i)).smul (hm _)

variable [IsProbabilityMeasure P]

theorem IncrementControl.time_limit (h : IncrementControl P F C T)
    (hm : ∀ t, Measurable (F t)) (hc : ∀ w, ContinuousOn (fun u => F u w) (Ici 0)) :
    MeanSquareLimit P T (timeSums F) (timePart F T) := by
  intro ε he
  have hl : Tendsto (fun r : ℝ => (1+T)^2 * (T*(C*r))) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using ((hi.const_mul C).const_mul T).const_mul ((1+T)^2)
  obtain ⟨r,hr,hb⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (hl.eventually (gt_mem_nhds he))).exists
  refine ⟨r,hr,fun π N hp => ?_⟩
  have ht : 0 ≤ T := hp.start ▸ hp.endpt ▸ hp.mono (Nat.zero_le N)
  have hd := h.extend.drift (fun t => hm _) (extendTime_cont hc) hp
  have heq (w) : quadError (fun u => extendTime F u w) T π N =
      timePart F T w - timeSums F π N w := by
    rw [← timePart_eq ht,← timeSums_eq hp]
    rfl
  simpa only [heq,Small] using And.intro hd.1 (hd.2.trans_lt hb)

theorem IncrementControl.time_square (h : IncrementControl P F C T)
    (hm : ∀ t, Measurable (F t)) (hc : ∀ w, ContinuousOn (fun u => F u w) (Ici 0))
    (ht : 0 ≤ T) (hs : ∀ t ∈ Icc 0 T, Square P (F t)) : Square P (timePart F T) := by
  obtain ⟨r,hr,hq⟩ := h.time_limit hm hc 1 zero_lt_one
  obtain ⟨π,N,hp⟩ := partition_exists ht hr
  have hi := square_of_int ((timePart_meas hm hc ht).sub (timeSums_meas hm π N))
    (hq π N hp).1
  have hj : Square P (timeSums F π N) :=
    Square.finSum _ fun i h' => (hs (π i) (hp.inside (Finset.mem_range.mp h').le)).smul _
  exact (hi.add hj).ae (ae_of_all _ fun w => sub_add_cancel _ _)

end
end Landau.Velocity.Walk
