module
public import Sharp.TagHeatBound27
public import Sharp.TagHeatField
public import Sharp.TagBandSupport
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {d : ℕ} {φ : Space d → ℝ} {A : ℝ}

theorem tag_heat_field_bound (hd : 2 ≤ d) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : Space d, (∀ i, |M i| ≤ 2) →
      ∀ r a : ℝ, |r| ≤ 1 → |a| ≤ A → ∀ y z,
        |tag_heat_field M r a φ y z| ≤ C * (1+r2 z) := by
  obtain ⟨Cb,hCb,hback⟩ := tag_backward_translate_bound hd hφ hc 2 (by norm_num)
  obtain ⟨Cv,hCv,hvel⟩ := tag_velocity_bound hφ hc
  refine ⟨Cb+A*Cv,add_nonneg hCb (mul_nonneg hA hCv),?_⟩
  intro M hM r a hr ha y z
  unfold tag_heat_field
  calc
    |Landau.Velocity.backward M (fun u => φ (u+r • z)) y +
        ∑ i, (a*z i)*D i φ (y+r • z)| ≤
      |Landau.Velocity.backward M (fun u => φ (u+r • z)) y| +
        |∑ i, (a*z i)*D i φ (y+r • z)| := abs_add_le _ _
    _ ≤ Cb*(1+r2 z)+A*Cv*(1+r2 z) := by
      refine add_le_add (hback M hM r hr y z) ?_
      calc
        |∑ i, (a*z i)*D i φ (y+r • z)| ≤ (|a|)*Cv*(1+r2 z) := hvel r a y z
        _ ≤ A*Cv*(1+r2 z) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ha hCv)
            (add_nonneg (by norm_num) (r2_nonneg z))
    _ = (Cb+A*Cv)*(1+r2 z) := by ring

#print axioms tag_heat_field_bound

end
end Landau.Sharp
