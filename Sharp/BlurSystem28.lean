module
public import Sharp.ShiftEquivariant28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur

open Landau.Dynamics Landau.Velocity.Atom

variable {x y z : Space d} {α β q δ : ℝ}


variable {M N : ℝ → Space d} (hM : ∀ i, Continuous (fun t => M t i))
    (hN : ∀ i, Continuous (fun t => N t i))
    (ha : 0 ≤ a) (hn : ∀ t i, N t i = a^2 * M t i)

include ha hn


theorem noise_scale (i : Channel d) (s : ℝ) (x : Space d) :
    a • maxwellNoise M i s x = maxwellNoise N i s (a • x) := by
  rcases i with i|⟨i,k⟩
  · rw [maxwellNoise,maxwellNoise,hn,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq ha,smul_smul]
    ring_nf
  simp only [maxwellNoise,spinVec,Pi.smul_apply,smul_eq_mul]
  module

theorem average_scale (δ t : ℝ) (f : Space d → ℝ) (x : Space d) :
    (maxwellSystem M hM).average δ t (f ∘ (fun z => a • z)) x =
      (maxwellSystem N hN).average δ t f (a • x) := by
  refine congrArg uniform (funext fun i => ?_)
  rcases i with ⟨i,b⟩
  cases b <;> simp [System.jump,maxwellSystem,Walk.move,smul_add,smul_sub,
    smul_comm a _ (maxwellNoise M i t x),noise_scale ha hn,smul_comm a _ ((2:ℝ) • x),
    smul_comm a (2:ℝ) x]

variable [NeZero d]

theorem grid_scale (x : Space d) (δ : ℝ) (k : ℕ)
    {f : Space d → ℝ} {B : ℝ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ B) :
    pairing ((maxwellSystem M hM).law (Measure.dirac x) δ k) (f ∘ (fun z => a • z)) =
      pairing ((maxwellSystem N hN).law (Measure.dirac (a • x)) δ k) f := by
  let S := maxwellSystem M hM
  let T := maxwellSystem N hN
  induction k generalizing f with
  | zero => simp [pairing,System.law_zero]
  | succ k ih =>
    have hl : Continuous (fun z : Space d => a • z) := by fun_prop
    rw [S.test_step (hf.comp hl) (fun y => hb (a • y)),T.test_step hf hb]
    have he : S.average δ (k*δ) (f ∘ (fun z => a • z)) =
        T.average δ (k*δ) f ∘ (fun z => a • z) :=
      funext (average_scale hM hN ha hn δ (k*δ) f)
    rw [he]
    exact ih (T.average_continuous _ _ hf) (T.average_le _ _ hb)

#print axioms grid_scale

end Blur

end
end Landau.Sharp
