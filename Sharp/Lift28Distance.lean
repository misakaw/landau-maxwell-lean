module
public import Sharp.Lift28Aligned
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Lift

theorem distance_sq {w : Space 3}
    (hw : r2 w = 1) (v : Space 3) :
    distance w v ^ 2 = r2 v - (vdot w v)^2 := by
  have hcs : (vdot w v)^2 ≤ r2 w * r2 v := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) w v
    simpa [vdot, r2] using h
  unfold distance
  rw [Real.sq_sqrt (sub_nonneg.mpr (by rw [hw, one_mul] at hcs; linarith))]

theorem sparse {ρ : Measure (Space 3)} (hn : Normalized ρ) {w : Space 3}
    (hw : r2 w = 1)
    (hs : ∀ᵐ v ∂ρ, distance w v = 0 ∨ Real.sqrt 3 / 2 ≤ distance w v) :
    Real.sqrt 3 * first ρ w ≤ 2 * Thin.transverse ρ w := by
  let c : ℝ := Real.sqrt 3 / 2
  let d : Space 3 → ℝ := fun v => distance w v
  let p : Space 3 → ℝ := fun v => (vdot w v)^2
  have hdotLp : MemLp (fun v : Space 3 => vdot w v) 2 ρ :=
    memLp_finsetSum Finset.univ (f := fun i (v : Space 3) => w i * v i)
      (fun i _ => (hn.toSecondMoments.velocity i).const_mul _)
  have hdotSq : Integrable p ρ := by
    simpa [p] using hdotLp.integrable_sq
  have hr2 : Integrable (r2 (d := 3)) ρ := hn.toSecondMoments.total.integrable
  have hrad : Integrable (fun v : Space 3 => r2 v - p v) ρ := hr2.sub hdotSq
  have hdsq : Integrable (fun v : Space 3 => d v ^ 2) ρ := by
    apply hrad.congr
    filter_upwards with v
    simpa [d, p] using (distance_sq hw v).symm
  have htrans : Thin.transverse ρ w = ∫ v, d v ^ 2 ∂ρ := by
    unfold Thin.transverse
    apply integral_congr_ae
    filter_upwards with v
    simpa [d] using (distance_sq hw v).symm
  have hpoint : ∀ᵐ v ∂ρ, c * d v ≤ d v ^ 2 := by
    filter_upwards [hs] with v hv
    rcases hv with hz | hlarge
    · change c * distance w v ≤ distance w v ^ 2
      rw [hz]
      simp [c]
    · have hd : 0 ≤ d v := by exact Real.sqrt_nonneg _
      change c * distance w v ≤ distance w v ^ 2
      have hm := mul_le_mul_of_nonneg_right hlarge hd
      simpa [c, pow_two] using hm
  have hlower : c * first ρ w ≤ Thin.transverse ρ w := by
    calc
      c * first ρ w = ∫ v, c * d v ∂ρ := by
        rw [first, integral_const_mul]
      _ ≤ ∫ v, d v ^ 2 ∂ρ := integral_mono_ae
        ((integrable_distance hn w).const_mul c) hdsq hpoint
      _ = Thin.transverse ρ w := htrans.symm
  have hfirst : 0 ≤ first ρ w := by
    unfold first
    exact integral_nonneg (fun v => Real.sqrt_nonneg _)
  have hc : Real.sqrt 3 ≤ 2*c := by
    dsimp [c]
    exact le_of_eq (by ring)
  calc
    Real.sqrt 3 * first ρ w ≤ (2*c) * first ρ w :=
      mul_le_mul_of_nonneg_right hc hfirst
    _ = 2 * (c * first ρ w) := by ring
    _ ≤ 2 * Thin.transverse ρ w :=
      mul_le_mul_of_nonneg_left hlower (by norm_num)

end Lift

end
end Landau.Sharp
