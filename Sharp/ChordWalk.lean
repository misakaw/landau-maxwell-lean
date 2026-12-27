module
public import Sharp.ChordBranch
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

theorem conditional_average [NeZero d] (M : ℝ → Space d)
    (hm : ∀ i, Continuous (fun t => M t i))
    (h : ℝ) (z : Space d) (k : ℕ) (f : Space d → ℝ) :
    paths d (k+1) (fun w => cond M h z w f) =
    paths d k (fun w => cond M h z w ((maxwellSystem M hm).average h (k*h) f)) := by
  let F := fun a => conditionalStep (M (k*h)) h a f
  rw [paths_succ]
  calc
    _ = uniform (fun a => paths d k fun w => cond M h z w (F a)) := by
      refine congrArg uniform (funext fun a => paths_congr (fun w hw => ?_))
      dsimp only [F]
      rw [cond_cons,hw]
    _ = paths d k (fun w => uniform (fun a => cond M h z w (F a))) := by
      unfold uniform
      rw [Avg.mul,Avg.sum (paths d k) Finset.univ (fun a w => cond M h z w (F a))]
    _ = _ := by
      refine congrArg (paths d k).val (funext fun w => ?_)
      rw [avg_exchange]
      exact congrArg (cond M h z w).val (funext fun x => kick_equal M hm h _ x f)

theorem observation_eq [NeZero d] (M : ℝ → Space d)
    (hm : ∀ i, Continuous (fun t => M t i))
    (h : ℝ) (z : Space d) (k : ℕ) {f : Space d → ℝ} {B : ℝ}
    (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ B) :
    paths d k (fun w => cond M h z w f) =
    pairing ((maxwellSystem M hm).law (Measure.dirac z) h k) f := by
  let S := maxwellSystem M hm
  induction k generalizing f with
  | zero =>
    change f z = ∫ x, f x ∂Measure.dirac z
    rw [integral_dirac]
  | succ k ih =>
    rw [conditional_average M hm, System.test_step _ hf hb]
    apply ih
    · unfold System.average uniform
      exact continuous_const.mul (continuous_finsetSum _ fun a _ =>
        hf.comp (System.jump_cont _ _ _ a))
    intro x
    rw [Real.norm_eq_abs]
    exact (uniform_abs _).trans (uniform_le fun a =>
      by simpa only [Real.norm_eq_abs] using hb (S.jump h (k*h) a x))

#print axioms observation_eq

end Chord

end
end Landau.Sharp
