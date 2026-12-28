module
public import Sharp.TagHeatFubini
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}




variable {φ : Space d → ℝ}

theorem tag_velocity_bound (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r a : ℝ) (x z : Space d),
      |∑ i, (a*z i)*D i φ (x+r • z)| ≤ |a| * C*(1+r2 z) := by
  choose B hB using fun i => (hc.fderiv_apply ℝ (e i)).exists_bound_of_continuous
    (smooth_D i hφ).continuous
  have hp (i : Fin d) := (norm_nonneg _).trans (hB i 0)
  refine ⟨∑ i, B i,Finset.sum_nonneg (fun i _ => hp i), fun r a x z => ?_⟩
  rw [Finset.mul_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_mul,mul_right_comm]
  have he : |D i φ (x+r • z)| ≤ B i := hB i _
  exact mul_le_mul (mul_le_mul_of_nonneg_left he (abs_nonneg _))
    (coord_bound i z) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (hp i))

def tag_heat_field (M : Space d) (r a : ℝ) (φ : Space d → ℝ) (x z : Space d) :=
  Landau.Velocity.backward M (fun u => φ (u+r • z)) x +
    ∑ i, (a*z i)*D i φ (x+r • z)

theorem tag_field_cont (hd : 2 ≤ d) (hφ : ContDiff ℝ ∞ φ)
    (M : Space d) (r a : ℝ) :
    Continuous (Function.uncurry (tag_heat_field M r a φ)) := by
  have hs (z : Space d) : ContDiff ℝ ∞ (fun u => φ (u+r • z)) := by fun_prop
  have h₁ (i : Fin d) : Continuous (D i φ) := (smooth_D i hφ).continuous
  have h₂ (i j : Fin d) : Continuous (D i (D j φ)) := (smooth_D i (smooth_D j hφ)).continuous
  have hv : Continuous (fun p : Space d × Space d => p.1 + r • p.2) :=
    continuous_fst.add (continuous_snd.const_smul r)
  have ht (i j : Fin d) : Continuous (fun p : Space d × Space d =>
      Landau.Velocity.tensor p.1 i j) := by
    unfold Landau.Velocity.tensor
    split_ifs <;> fun_prop
  change Continuous (fun p : Space d × Space d => tag_heat_field M r a φ p.1 p.2)
  simp only [tag_heat_field,fun x z => backward_expansion M x hd (hs z),
    tag_D_shift hφ,fun i => tag_D_shift (smooth_D i hφ)]
  refine Continuous.add (Continuous.sub ?_ ?_) ?_
  · refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact ((ht i j).add continuous_const).mul ((h₂ i j).comp hv)
  · refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
    exact ((continuous_apply i).comp continuous_fst).mul ((h₁ i).comp hv)
  refine continuous_finsetSum _ fun i _ => ?_
  exact (continuous_const.mul ((continuous_apply i).comp continuous_snd)).mul ((h₁ i).comp hv)

#print axioms tag_velocity_bound
#print axioms tag_field_cont

end
end Landau.Sharp
