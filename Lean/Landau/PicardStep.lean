module

public import Landau.PicardCost

@[expose] public section

/-! An exponentially weighted error makes one Picard iteration a
contraction. Each target time may use its own sufficiently fine
partition. The two motions always use the same partition. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
  {μ : Measure (Space d)} {z : Space d} {π : ℕ → ℝ} {N : ℕ} {r T a c : ℝ}

namespace Motion

def rate (d : ℕ) (T : ℝ) := 8 * combinedCost d T

theorem rate_nonneg (d : ℕ) (T : ℝ) : 0 ≤ rate d T :=
  mul_nonneg (by norm_num) (combinedCost_nonneg _ _)

structure Fits (X : Motion P μ z) (a T t : ℝ) (u : Rule d) : Prop where
  measurable : Measurable u
  adapted : Measurable[X.info t] (u ∘ traceNoise X.noise)
  error : SquareBound P (fun w => X.path t w - u (traceNoise X.noise w))
    (a*Real.exp (rate d T*t))

def Common (X Y : Motion P μ z) (a T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∃ u, X.Fits a T t u ∧ Y.Fits a T t u

variable [NeZero d] [IsProbabilityMeasure P]
variable (X Y : Motion P μ z)

theorem improve (hi : StepIsometry P X.info X.noise)
    (ha : 0 < a) (ht : t ≤ T) (hp : Partition π N t r)
    (hr : Small P (fun w => X.path t w -
      itoSum drag (physicalK μ) X.noise X.path (fun _ => z) π N w)
      (a*Real.exp (rate d T*t)/8))
    (u : ℕ → Rule d) (hu : ∀ i < N, X.Fits a T (π i) (u i)) :
    X.Fits (a/2) T t (predict μ z π N u) := by
  refine ⟨predict_meas _ _ (fun i h => (hu i h).measurable),
    X.predict_adapted hp (fun i h => (hu i h).adapted),?_⟩
  let U := fun i => X.path (π i)
  let V := fun i => u i ∘ traceNoise X.noise
  let J := sketch μ z π N X.noise U
  have hm : Measurable J :=
    sketch_meas _ _ (fun j _ _ => (X.standard.adapted j).measurable)
      (fun _ _ => X.adapted.measurable)
  have hv : SquareBound P (fun w => X.path t w - J w) (a*Real.exp (rate d T*t)/8) :=
    ⟨square_of_int (X.eqn.measurable t |>.sub hm) hr.1,hr.2.le⟩
  have he := X.sketch_error hi hp ht (U := U) (V := V) (a := a) (c := rate d T)
    (fun _ _ => X.adapted _) (fun i h => (hu i h).adapted) (fun i h => (hu i h).error)
  have hb : combinedCost d T * a * expSum π N (rate d T) ≤ a*Real.exp (rate d T*t)/8 := by
    have h := mul_le_mul_of_nonneg_left (hp.exp_le (rate d T)) ha.le
    unfold rate at *
    linarith only [h]
  have hh := hv.add (he.mono hb)
  rw [show 2*(a*Real.exp (rate d T*t)/8+a*Real.exp (rate d T*t)/8) =
      a/2*Real.exp (rate d T*t) by ring] at hh
  change SquareBound P (fun w => X.path t w -
    (predict μ z π N u ∘ traceNoise X.noise) w) _
  rw [hp.predict_apply]
  simpa only [J,sub_add_sub_cancel] using hh

theorem halve (hx : StepIsometry P X.info X.noise) (hy : StepIsometry P Y.info Y.noise)
    (ha : 0 < a) (h : X.Common Y a T) : X.Common Y (a/2) T := by
  intro t ht
  have he : 0 < a*Real.exp (rate d T*t)/8 := by positivity
  obtain ⟨r,hr,h₁⟩ := X.eqn.limit t ht.1 _ he
  obtain ⟨s,hs,h₂⟩ := Y.eqn.limit t ht.1 _ he
  obtain ⟨π,N,hp⟩ := partition_exists ht.1 (lt_min hr hs)
  have hf (i : ℕ) : ∃ u, i < N → X.Fits a T (π i) u ∧ Y.Fits a T (π i) u := by
    by_cases hi : i < N
    · have hh := hp.inside hi.le
      obtain ⟨u,hu⟩ := h (π i) ⟨hh.1,hh.2.trans ht.2⟩
      exact ⟨u,fun _ => hu⟩
    exact ⟨fun _ => z,fun hii => (hi hii).elim⟩
  choose u hu using hf
  exact ⟨_,X.improve hx ha ht.2 hp (h₁ _ _ (hp.enlarge (min_le_left _ _)))
    u (fun i hi => (hu i hi).1),Y.improve hy ha ht.2 hp
      (h₂ _ _ (hp.enlarge (min_le_right _ _))) u (fun i hi => (hu i hi).2)⟩

end Motion

end
end Landau.Velocity.Walk
