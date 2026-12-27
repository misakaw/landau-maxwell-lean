module
public import Sharp.ClockDistance
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


/-- Terminal value of a scalar equation with constant damping rate. -/
def clockResponse (L z : ℝ) (g : ℝ → ℝ) :=
  Real.exp (-L)*z + ∫ x in (0:ℝ)..1, Real.exp (L*(x-1))*g x

theorem clock_response_limit {L D z : ℝ} {g : ℝ → ℝ} {F : ℕ → ℕ → ℝ}
    (hL : 0 < L) (hg : Continuous g) (hz : ∀ n, F n 0 = z)
    (hs : ∀ n k, F n (k+1) = clockEuler L D g (mesh 1 n) (F n k) k) :
    Tendsto (fun n => F n (n+1)) refineNat (𝓝 (clockResponse L z g)) := by
  let G := fun x => Real.exp (L*x)*g x
  let f := fun x => Real.exp (-L*x)*(z+∫ y in (0:ℝ)..x, G y)
  have hG : Continuous G :=
    (continuous_const.mul continuous_id').rexp.mul hg
  have hf (x : ℝ) : HasDerivAt f (g x-L*f x) x := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 x)
      hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
    have he := ((hasDerivAt_id' x).const_mul (-L)).exp
    apply (he.fun_mul (hi.const_add z)).congr_deriv
    have hx : Real.exp (-L*x) * Real.exp (L*x) = 1 := by
      rw [← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
    dsimp only [G,f]
    linear_combination g x * hx
  have h₀ (n : ℕ) : F n 0 = f 0 := by simp [hz,f]
  have hu := clockEuler_limit hL hg hf h₀ hs
  have he : f 1 = clockResponse L z g := by
    simp only [f,mul_one,clockResponse,mul_add,← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [G]
    rw [← mul_assoc,← Real.exp_add]
    ring_nf
  rwa [he] at hu

variable [NeZero d]

def clockObs (μ : Measure (Space d)) (z : Space d) (a b : ℝ)
    (f : Space d → Space d → ℝ) (n k : ℕ) :=
  ∫ w, f (clockSample μ z a n k w) (clockSample μ z b n k w) ∂toss d

theorem clockObs_limit (μ : Measure (Space d)) (z : Space d) (a b : ℝ)
    (f : Space d → Space d → ℝ) {L D : ℝ} {g : ℝ → ℝ}
    (hL : 0 < L) (hg : Continuous g)
    (h : ∀ r, 0 ≤ r → ∀ k x y,
      uniform (fun u => f ((clockSystem μ a).step r k u x)
        ((clockSystem μ b).step r k u y)) = clockEuler L D g r (f x y) k) :
    Tendsto (fun n => clockObs μ z a b f n (n+1)) refineNat
      (𝓝 (clockResponse L (f z z) g)) := by
  refine clock_response_limit (F := clockObs μ z a b f) (D := D) hL hg ?_ ?_
  · intro n
    change (∫ _w, f z z ∂toss d) = _
    simp
  intro n k
  let X := clockSample μ z a n k
  let Y := clockSample μ z b n k
  let H := fun (w : Seed d) (i : Event d) =>
    f ((clockSystem μ a).step (mesh 1 n) k i (X w))
      ((clockSystem μ b).step (mesh 1 n) k i (Y w))
  have hp : Past k (fun w => (X w,Y w)) :=
    (iterate_past _ _ _).pair (iterate_past _ _ _)
  have hh : Past k H := hp.comp (fun p i =>
    f ((clockSystem μ a).step (mesh 1 n) k i p.1)
      ((clockSystem μ b).step (mesh 1 n) k i p.2))
  have hi := (hp.comp (fun p => f p.1 p.2)).int
  change (∫ w, H w (w k) ∂toss d) = _
  rw [hh.average]
  have hf (w : Seed d) : uniform (H w) =
      clockEuler L D g (mesh 1 n) (f (X w) (Y w)) k :=
    h _ (mesh_pos zero_lt_one n).le _ _ _
  simp_rw [hf,clockEuler]
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  rfl

#print axioms clockObs_limit

end
end Landau.Sharp
