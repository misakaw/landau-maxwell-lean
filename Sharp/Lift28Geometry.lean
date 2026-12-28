module
public import Sharp.Charge28Result
public import Sharp.ThinLine28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Lift

open Landau.Dynamics Landau.Velocity.Atom

def distance (w v : Space 3) : ℝ := Real.sqrt (r2 v-(vdot w v)^2)

def first (ρ : Measure (Space 3)) (w : Space 3) : ℝ :=
  ∫ v, distance w v ∂ρ

theorem distance_axis (k : Fin 3) (v : Space 3) :
    distance (e k) v = Real.sqrt (r2 (Shift.off k v)) := by
  unfold distance
  rw [vdot_basis_left, ← Shift.off_sq]

theorem continuous_distance (w : Space 3) : Continuous (distance w) := by
  change Continuous (fun v : Space 3 => Real.sqrt
    ((∑ i : Fin 3, (v i)^2) - (∑ i : Fin 3, w i * v i)^2))
  fun_prop

theorem integrable_distance {ρ : Measure (Space 3)} (hn : Normalized ρ)
    (w : Space 3) : Integrable (distance w) ρ := by
  let _ := hn.prob
  have hbase : Integrable (fun v : Space 3 => 1 + r2 v) ρ :=
    (integrable_const 1).add hn.toSecondMoments.total.integrable
  refine hbase.mono' (continuous_distance w).aestronglyMeasurable ?_
  filter_upwards with v
  change |Real.sqrt (r2 v - (vdot w v)^2)| ≤ 1 + r2 v
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs : Real.sqrt (r2 v - (vdot w v)^2) ≤ Real.sqrt (r2 v) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (vdot w v)])
  have hsq := Real.sq_sqrt (r2_nonneg v)
  nlinarith [Real.sqrt_nonneg (r2 v), sq_nonneg (Real.sqrt (r2 v) - 1)]

theorem first_image_axis (ρ : Measure (Space 3)) (P : Similarity 3)
    (hp : P.offset = 0) (hf : P.factor = 1) (k : Fin 3) :
    first (P.image 1 ρ) (e k) = first ρ (P.L.symm (e k)) := by
  unfold first
  rw [P.image_integral zero_lt_one]
  simp only [one_mul]
  apply integral_congr_ae
  filter_upwards with v
  have hdot : vdot (e k) (P.act v) = vdot (P.L.symm (e k)) v := by
    have h := P.dot (P.L.symm (e k)) v
    rw [P.L.apply_symm_apply, hf, one_mul] at h
    rw [Similarity.act, hp, add_zero, h]
  have hnorm : r2 (P.act v) = r2 v := by
    rw [Similarity.act, hp, add_zero, P.square, hf, one_mul]
  unfold distance
  rw [hnorm, hdot]

def Aligned (ρ : Measure (Space 3)) (w : Space 3) : Prop :=
  r2 w = 1 ∧ ∀ u, r2 u = 1 → Thin.transverse ρ w ≤ Thin.transverse ρ u

/-- A principal frame can be chosen so that its selected coordinate axis also
preserves the first transverse-radius moment. -/
theorem axes_with_first {ξ : Curve 3} (hv : Weak ξ)
    (hn : Normalized (ξ 0)) :
    ∃ (γ : Curve 3) (k : Fin 3) (w : Space 3),
      MomentFlow γ ∧ MinDiffusion (γ 0) (diffusivity (γ 0) k) ∧
      r2 w = 1 ∧
      Thin.transverse (ξ 0) w = order 3 * diffusivity (γ 0) k ∧
      first (ξ 0) w = first (γ 0) (e k) ∧
      ∀ t, 0 < t → ScaledD γ t = ScaledD ξ t := by
  obtain ⟨P, hp, hf, hs⟩ := hn.axes
  let γ : Curve 3 := P.path 1 ξ
  have hm : MomentFlow γ := P.standard_path zero_lt_one hv hs
  have hzero : γ 0 = P.image 1 (ξ 0) := by
    dsimp [γ]
    exact P.path_zero 1 ξ
  obtain ⟨k, hk⟩ := Small.min_exists hm
  let w : Space 3 := P.L.symm (e k)
  have hw : r2 w = 1 := by
    have h := P.dot w w
    rw [show P.L w = e k by simp [w], vdot_self, basis_r2, hf, one_mul,
      vdot_self] at h
    exact h.symm
  have htrans : Thin.transverse (ξ 0) w = order 3 * diffusivity (γ 0) k := by
    have hdot (v : Space 3) : vdot w v = (P.act v) k := by
      have h := P.dot w v
      rw [show P.L w = e k by simp [w], hf, one_mul, vdot_basis_left] at h
      rw [Similarity.act, hp, add_zero]
      exact h.symm
    have hdiag : Velocity.diagonal (P.image 1 (ξ 0)) k =
        ∫ v, (P.act v k)^2 ∂ξ 0 := by
      rw [Velocity.diagonal, Velocity.rawMoment, P.image_integral zero_lt_one]
      simp only [one_mul]
      apply integral_congr_ae
      filter_upwards with v
      simp only [pow_two]
    have hline : (∫ v, (vdot w v)^2 ∂ξ 0) =
        ∫ v, (P.act v k)^2 ∂ξ 0 := by
      apply integral_congr_ae
      filter_upwards with v
      rw [hdot]
    rw [Thin.transverse_eq hn, hzero, Velocity.diffusivity, hdiag, ← hline]
    unfold order
    field_simp
  have hfirst : first (ξ 0) w = first (γ 0) (e k) := by
    rw [hzero]
    exact (first_image_axis (ξ 0) P hp hf k).symm
  refine ⟨γ, k, w, hm, ?_, hw, htrans, hfirst, ?_⟩
  · simpa [γ] using hk
  · intro t ht
    rw [ScaledD, ScaledD, (hv.frame_at (static_estimate (by norm_num : 2 ≤ 3)) hn hf ht).2]

end Lift

end
end Landau.Sharp
