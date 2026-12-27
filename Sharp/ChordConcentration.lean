module
public import Sharp.ChordDeviation
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

variable {c : ℝ → ℝ} {T : ℝ}

def errorSq (d : ℕ) (T h : ℝ) (k : ℕ) (p : Space d) :=
  (k:ℝ) * (smallCoeff d T * h * (gain d h ^ k * r2 p))^2

theorem error_step (hd : 2 ≤ d) (hh : 0 ≤ h) (hs : h ≤ 1/2)
    (k : ℕ) (a : Event d) (p : Space d) :
    errorSq d T h k (dual h a p) + (smallCoeff d T*h*r2 p)^2 ≤ errorSq d T h (k+1) p := by
  have hu := turn_upper hd hh (show h ≤ 1 by linarith) (a.1,!a.2) p
  have hg := gain_ge hd hh
  have hg' := zero_le_one.trans hg
  have hl : gain d h ^ k * r2 (dual h a p) ≤ gain d h ^ (k+1) * r2 p := by
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (pow_nonneg hg' _)
  have hl' : r2 p ≤ gain d h ^ (k+1) * r2 p :=
    le_mul_of_one_le_left (r2_nonneg _) (one_le_pow₀ hg)
  have hsq {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
      (smallCoeff d T*h*x)^2 ≤ (smallCoeff d T*h*y)^2 := by
    rw [mul_pow,mul_pow (smallCoeff d T*h) y]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy _) (sq_nonneg _)
  rw [errorSq,errorSq,Nat.cast_succ,add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (hsq (mul_nonneg (pow_nonneg hg' _) (r2_nonneg _)) hl) (by positivity))
    (hsq (r2_nonneg _) hl')

theorem concentration [NeZero d] (hd : 2 ≤ d) (hh : 0 ≤ h) (hs : h ≤ 1/2)
    (hc : ∀ t, 0 ≤ t → 0 ≤ c t ∧ c t ≤ 2) {k : ℕ} (hk : k*h ≤ T)
    (p : Space d) :
    paths d k (fun w => (energyOf (scalar c) h w p - integrated 2 c h k*r2 p)^2)
      ≤ errorSq d T h k p := by
  induction k generalizing p with
  | zero =>
    change (0-0*r2 p)^2 ≤ _
    simp [errorSq]
  | succ k ih =>
    let F := fun w : History d => energyOf (scalar c) h w p
    let X := integrated 2 c h k*r2 p
    have hx : paths d (k+1) F = integrated 2 c h (k+1)*r2 p := scalar_mean hd hh c _ p
    have hl := variance_eq (paths d (k+1)) F X
    rw [hx] at hl
    refine (le_add_of_nonneg_right (sq_nonneg (integrated 2 c h (k+1)*r2 p-X))).trans
      (hl.symm.le.trans ?_)
    rw [paths_succ]
    apply uniform_le
    intro a
    have hk' : (k:ℝ)*h ≤ T := by rw [Nat.cast_succ] at hk; linarith
    let f := fun w : History d => energyOf (scalar c) h w (dual h a p)
    let v := input (scalar c (k*h)) h a p
    have he : (paths d k fun w => (F (a::w)-X)^2) =
        paths d k (fun w => (f w+v-X)^2) := by
      refine paths_congr fun w hw => ?_
      simp only [F,energyOf,hw,f,v]
    have hm : paths d k f = integrated 2 c h k*r2 (dual h a p) :=
      scalar_mean hd hh c _ _
    rw [he,variance_shift,hm]
    exact (add_le_add (ih hk' (dual h a p)) (sq_le_sq.mpr
      ((step_deviation hd hh hs hc hk' a p).trans (le_abs_self _)))).trans
        (error_step hd hh hs k a p)

#print axioms concentration

end Chord

end
end Landau.Sharp
