module

public import Landau.StochasticIntegral

@[expose] public section

/-! Separation of the exact SDE into ordinary and stochastic integrals,
for both the random-start problem and the scaled problems. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {μ : Measure (Space d)} {S : System d} {K : Diffusion d} {T : ℝ}

theorem Represents.cont [NeZero d] (h : Represents S K) (i : Axis d) (t : ℝ) :
    Continuous (K i t) := by
  have hp := count_pos d
  cases i with
  | inl i =>
    have he : K (.inl i) t = fun x =>
        (Real.sqrt (count d))⁻¹ • S.noise (.inl i) t x := by
      funext x
      rw [h.cart,inv_smul_smul₀ (by positivity)]
    rw [he]
    exact (continuous_const (y := (Real.sqrt (count d))⁻¹)).smul (S.noise_smooth (.inl i) t).continuous
  | inr p =>
    have he : K (.inr p) t = fun x =>
        (Real.sqrt (count d/2))⁻¹ • S.noise (.inr p.1) t x := by
      funext x
      rw [h.up,inv_smul_smul₀ (by positivity)]
    rw [he]
    exact (continuous_const (y := (Real.sqrt (count d/2))⁻¹)).smul (S.noise_smooth (.inr p.1) t).continuous

namespace Experiment
variable [NeZero d] (E : Experiment d)

theorem path_control (M : Model d) (T : ℝ) (ht : 0 ≤ T) :
    ∃ C, IncrementControl E.P (E.path M) C T := by
  obtain ⟨C,hg⟩ := M.control T ht
  exact ⟨1+incrementBound C T M.start,
    (add_pos zero_lt_one (incrementBound_pos _ _ _)).le,
    fun _ _ hs hst ht => E.second_increment M hg hs hst ht⟩

theorem fixed_ito (hc : E.ContinuousPaths) (M : Model d) (ha : M.sys.Affine)
    (h : Represents M.sys K) {a : ℝ}
    (hb : ∀ x y, M.sys.drift x - M.sys.drift y = a • (x-y)) :
    ItoSolution E.P M.sys.drift K E.brown (E.path M) (fun _ => M.start) :=
  (E.solves hc M ha h).separate (Square.const _) measurable_const h.cont E.brown_meas
    M.sys.drift_smooth.continuous hb (E.path_control M)

variable [IsProbabilityMeasure μ]

theorem flow_control (ha : S.Affine) (hμ : SecondMoments μ) (T : ℝ) (ht : 0 ≤ T) :
    ∃ C, IncrementControl (E.P.prod μ) (E.flow ha) C T := by
  obtain ⟨C,hg⟩ := ha.controlled T ht
  let c (z : Space d) := 1 + incrementBound C T z
  have hc (z : Space d) : 0 ≤ c z := (add_pos zero_lt_one (incrementBound_pos _ _ _)).le
  let R := c 0 + ∑ i, c (e i)
  have hR : 0 ≤ R := add_nonneg (hc 0) (Finset.sum_nonneg (fun _ _ => hc _))
  let W := ∫ z, weight z ∂μ
  have hw : 0 ≤ W := integral_nonneg fun z => (weight_pos z).le
  have hM := meanConstant_pos d
  refine ⟨meanConstant d * R * W,by positivity,fun s t hs hst hu => ?_⟩
  let F (w : Records d) (z : Space d) := E.flow ha t (w,z) - E.flow ha s (w,z)
  have hm : Measurable (Function.uncurry F) := (E.flow_meas ha t).sub (E.flow_meas ha s)
  have hf w : Aff (F w) := (E.flow_affine ha t w).sub (E.flow_affine ha s w)
  have hb (z : Space d) (hz : c z ≤ R) :
      Integrable (fun w => r2 (F w z)) E.P ∧ (∫ w, r2 (F w z) ∂E.P) ≤ R*(t-s) := by
    have he : (fun w => r2 (F w z)) =ᵐ[E.P] fun w => r2 (E.path (ha.atStart z) t w -
        E.path (ha.atStart z) s w) := by
      filter_upwards [E.flow_section ha t z,E.flow_section ha s z] with w hx hy
      unfold F
      rw [hx,hy]
    have hh := E.second_increment (ha.atStart z) hg hs hst hu
    exact ⟨hh.1.congr he.symm,(integral_congr_ae he).trans_le
      (hh.2.trans (mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hst)))⟩
  have hi (i : Fin d) : c (e i) ≤ R :=
    (Finset.single_le_sum (f := fun j => c (e j)) (fun _ _ => hc _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (hc 0))
  have hh := random_int hμ hm hf (hb 0 (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => hc _))) (fun i => hb _ (hi i))
  exact ⟨hh.1,hh.2.trans_eq (by unfold W; ring)⟩

theorem velocity_ito (hc : E.ContinuousPaths) (hμ : SecondMoments μ) :
    ItoSolution (E.P.prod μ) (fun x => (-2:ℝ) • x) (physicalK μ) E.drivers
      (E.velocity μ) Prod.snd := by
  have hz : Square (E.P.prod μ) Prod.snd :=
    fun i => (hμ.velocity i).comp_measurePreserving measurePreserving_snd
  exact (E.velocity_sde hc hμ).separate hz measurable_snd (physical_rep μ).cont
    (fun i t => (E.brown_meas i t).comp measurable_fst) (by fun_prop)
    (a := -2) (fun _ _ => (smul_sub _ _ _).symm) (E.flow_control (physical_affine μ) hμ)

end Experiment

end
end Landau.Velocity.Walk

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}


theorem local_ito [NeZero d] {E : Experiment d} (hc : E.ContinuousPaths)
    (μ : Measure (Space d)) (z : Space d) (h : ℝ) :
    ItoSolution E.P (scaledDrift μ z h) (localK μ z h) E.brown
      (E.path (localModel μ z h)) (fun _ => 0) := by
  refine E.fixed_ito hc (localModel μ z h) ((parametric μ z).affine h)
    (local_rep μ z h) (a := -2*h) ?_
  intro x y
  ext i
  simp only [localModel,localSystem,scaledDrift,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring


end
end Landau.Velocity.Atom
