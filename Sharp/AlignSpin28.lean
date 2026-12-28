module
public import Sharp.AlignOrthogonal28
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

theorem alternating (x A B : Space d) :
    (∑ k, ∑ l, (x k * A l-x l * A k)*(x k*B l-x l * B k)) =
      2*(r2 x * (∑ i, A i*B i) - (∑ i, A i*x i)*(∑ i, B i*x i)) := by
  let F := fun k l => (x k)^2 * (A l * B l) - (A k*x k)*(B l*x l)
  have he (k l : Fin d) :
      (x k * A l-x l * A k)*(x k*B l-x l * B k) = F k l + F l k := by
    unfold F
    ring
  simp_rw [he,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k l => F l k)]
  simp only [F,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,r2]
  ring

theorem conjugated_spin (hp : Orthogonal P) (x : Space d) (i k : Fin d) :
    (∑ l, ∑ m, P (spinVec l m (P.symm x)) i * P (spinVec l m (P.symm x)) k) =
      2 * ((if i=k then r2 x else 0) - x i*x k) := by
  have ha := alternating (P.symm x) (fun m => P (e m) i) (fun m => P (e m) k)
  simp only [spinVec,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [ha,hp.rows,hp.coord,hp.coord,P.apply_symm_apply,hp.inverse.norm]
  simp [mul_ite]

def noise (P : Space d ≃L[ℝ] Space d) (M : ℝ → Fin d → ℝ) :
    Channel d → ℝ → Space d → Space d
  | .inl i, t, x => maxwellNoise M (.inl i) t x
  | .inr a, t, x => P (maxwellNoise M (.inr a) t (P.symm x))

theorem noise_same (hp : Orthogonal P) (M : ℝ → Fin d → ℝ) (t : ℝ) (x : Space d)
    (i k : Fin d) :
    (∑ a, noise P M a t x i * noise P M a t x k) =
      ∑ a, maxwellNoise M a t x i * maxwellNoise M a t x k := by
  rw [channels,channels]
  apply congrArg (_ + ·)
  simp only [noise,maxwellNoise,map_smul,Pi.smul_apply,smul_eq_mul]
  simp only [mul_mul_mul_comm (Real.sqrt (count d / order d)) _
    (Real.sqrt (count d / order d)) _,← Finset.mul_sum]
  rw [conjugated_spin hp,spin_product]

#print axioms noise_same

end Align

end
end Landau.Sharp
