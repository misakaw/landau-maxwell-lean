module

public import Landau.DynamicsGraph
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

/-!
# A finite variational graph energy produces actual weak derivatives

We first factor the bounded functional through the test map, then use
Hahn–Banach and Riesz. No injectivity assumption on the test map is needed.
-/

namespace Landau.Dynamics
open MeasureTheory Filter Topology LineDeriv
open scoped RealInnerProductSpace SchwartzMap ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

section Representation

variable {E H : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] (T : E →ₗ[ℝ] H) (L : E →ₗ[ℝ] ℝ)
  {C : ℝ}

omit [CompleteSpace H] in
theorem dual_bound (h : ∀ u, 2*L u - ‖T u‖^2 ≤ C) (u : E) :
    ‖L u‖ ≤ (C+1)*‖T u‖ := by
  have ht (t : ℝ) : 2*(t*L u)-t^2*‖T u‖^2 ≤ C := by
    simpa only [map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] using h (t • u)
  have hC : 0 ≤ C := by simpa using h 0
  by_cases h₀ : ‖T u‖ = 0
  · have hu : L u = 0 := by
      by_contra hne
      have hh := ht ((C+1)/L u)
      rw [div_mul_cancel₀ _ hne,h₀] at hh
      linarith
    simp [hu,h₀]
  · have hp := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h₀)
    have h₁ := ht (‖T u‖⁻¹)
    have h₂ := ht (-‖T u‖⁻¹)
    rw [← mul_pow,inv_mul_cancel₀ h₀,one_pow,← div_eq_inv_mul] at h₁
    rw [neg_sq,← mul_pow,inv_mul_cancel₀ h₀,one_pow,neg_mul,← div_eq_inv_mul] at h₂
    have ha : |L u / ‖T u‖| ≤ C+1 := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at ha
    rwa [Real.norm_eq_abs]

theorem dual_representation (h : ∀ u, 2*L u - ‖T u‖^2 ≤ C) :
    ∃ v : H, ∀ u, L u = ⟪v,T u⟫ := by
  obtain ⟨S,hS⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have hr (y : T.range) : T (S y) = (y : H) :=
    congrArg (fun x : T.range => (x : H)) (LinearMap.congr_fun hS y)
  have hb (y : T.range) : ‖L (S y)‖ ≤ (C+1)*‖y‖ := by
    have hu := dual_bound T L h (S y)
    rw [hr] at hu
    exact hu
  let A := (L.comp S).mkContinuous (C+1) hb
  obtain ⟨B,hB,_⟩ := exists_extension_norm_eq T.range A
  refine ⟨(InnerProductSpace.toDual ℝ H).symm B,fun u => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  let y := T.rangeRestrict u
  have he : T u = (y : H) := rfl
  rw [he,hB y]
  change L u = L (S y)
  have hh := dual_bound T L h (u - S y)
  rw [map_sub,map_sub,hr,he,sub_self,norm_zero,mul_zero] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

end Representation

variable {d : ℕ}

def testMap : VelocityTest d →ₗ[ℝ] VelocityL2 d :=
  (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure (Velocity.Space d))).toLinearMap

def graphDerivativeMap (c : GraphChannel d) : VelocityTest d →ₗ[ℝ] VelocityTest d where
  toFun := graphTestDerivative c
  map_add' φ ψ := by
    rcases c with i|⟨i,j⟩
    · exact lineDerivOp_add _ _ _
    · simp only [graphTestDerivative,rotTest,coordTest,lineDerivOp_add,map_add]
      abel
  map_smul' a φ := by
    rcases c with i|⟨i,j⟩
    · exact lineDerivOp_smul _ _ _
    · simp only [graphTestDerivative,rotTest,coordTest,lineDerivOp_smul,map_smul,
        RingHom.id_apply,smul_sub]

def graphFunctional (g : VelocityL2 d) (c : GraphChannel d) : VelocityTest d →ₗ[ℝ] ℝ where
  toFun φ := -⟪g,testMap (graphDerivativeMap c φ)⟫
  map_add' φ ψ := by simp only [map_add,inner_add_right,neg_add]
  map_smul' a φ := by simp only [map_smul,real_inner_smul_right,RingHom.id_apply,smul_eq_mul,mul_neg]

theorem weak_of_channel_ne_top {a : ℝ} {g : VelocityL2 d} {c : GraphChannel d}
    (ha : 0 < a) (h : graphChannelEnergy a g c ≠ ⊤) :
    ∃ v : VelocityL2 d, ∀ φ, -⟪g,testL2 (graphTestDerivative c φ)⟫ = ⟪v,testL2 φ⟫ := by
  refine dual_representation testMap (graphFunctional g c)
    (C := (graphChannelEnergy a g c).toReal / a) ?_
  intro φ
  rw [le_div_iff₀ ha,mul_comm]
  exact (ENNReal.ofReal_le_iff_le_toReal h).mp
    (le_iSup (fun ψ => ENNReal.ofReal (graphDualReal a g c ψ)) φ)

theorem weak_of_graphEnergy_ne_top {w : GraphChannel d → ℝ} {g : VelocityL2 d}
    (hw : ∀ c, 0 < w c) (h : graphEnergy w g ≠ ⊤) :
    ∃ v, HasWeakGraphDerivatives g v := by
  unfold graphEnergy at h
  have hh (c : GraphChannel d) := weak_of_channel_ne_top (hw c)
    (ENNReal.sum_ne_top.mp h c (Finset.mem_univ c))
  choose v hv using hh
  exact ⟨v,hv⟩

end
end Landau.Dynamics
