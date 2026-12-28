module
public import Sharp.AlignSpin28
public import Sharp.LinearPoint28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Align

open Landau.Dynamics Landau.Velocity.Atom

variable {P : Space d ≃L[ℝ] Space d} {j : Fin d} {x y w : Space d} {c z u v : ℝ}

variable {M : ℝ → Fin d → ℝ} (hM : ∀ i, Continuous (fun u => M u i))

/-- Rotate the angular drivers only. The independent coordinate drivers
are left unchanged for coupling the two physical initial points. -/
def system (P : Space d ≃L[ℝ] Space d) (M : ℝ → Fin d → ℝ)
    (hM : ∀ i, Continuous (fun u => M u i)) : Walk.System d where
  drift x := (-2:ℝ) • x
  noise := noise P M
  drift_smooth := by fun_prop
  noise_smooth := by
    rintro (i|⟨i,k⟩) t
    · exact (maxwellSystem M hM).noise_smooth (.inl i) t
    exact P.contDiff.comp (((maxwellSystem M hM).noise_smooth (.inr (i,k)) t).comp
      P.symm.contDiff)
  joint := by
    rintro (i|⟨i,k⟩)
    · exact (maxwellSystem M hM).joint (.inl i)
    exact P.continuous.comp (((maxwellSystem M hM).joint (.inr (i,k))).comp
      (continuous_fst.prodMk (P.symm.continuous.comp continuous_snd)))

theorem affine (P : Space d ≃L[ℝ] Space d) :
    (system P M hM).Affine := by
  constructor
  · intro x y c
    change (-2:ℝ) • (x+c • y) - (-2:ℝ) • x = c • ((-2:ℝ) • y - (-2:ℝ) • (0:Space d))
    module
  · rintro (i|⟨i,k⟩) t x y c
    · simp [system,noise,maxwellNoise]
    · simp only [system,noise,maxwellNoise,spinVec,map_add,map_smul,map_sub,map_zero,
        Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
      module

theorem op_eq (P : Space d ≃L[ℝ] Space d) (hp : Orthogonal P)
    (t : ℝ) (φ : Space d → ℝ) :
    (system P M hM).op t φ = (maxwellSystem M hM).op t φ := by
  funext x
  simp only [System.op,action_zero,uniform_add,system,maxwellSystem]
  apply congrArg (fun r : ℝ => uniform (fun _ : Channel d => Walk.along φ x ((-2:ℝ) • x)) + r)
  unfold uniform
  congr 1
  simp only [Walk.along,Finset.mul_sum,← mul_assoc,← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm,Finset.sum_comm (f := fun a i =>
    ∑ j, maxwellNoise M a t x i * maxwellNoise M a t x j * D j (D i φ) x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Finset.sum_comm (f := fun a j =>
    maxwellNoise M a t x i * maxwellNoise M a t x j * D j (D i φ) x)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul,← Finset.sum_mul,noise_same hp]

#print axioms op_eq
#print axioms affine

end Align

end
end Landau.Sharp
