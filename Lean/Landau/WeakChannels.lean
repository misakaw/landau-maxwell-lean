module

public import Landau.CostComponents
public import Landau.GraphRiesz
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

@[expose] public section

/-!
# The closed and distributional domains agree

Direction by direction, compact smooth tests detect all the components,
including rotations. The compact test space is dense in the Schwartz
topology, and both sides of the derivative identity are continuous there.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Dynamics LineDeriv
open scoped ContDiff RealInnerProductSpace SchwartzMap ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {u : Space d → ℝ} {G : VectorField d} {g : VelocityL2 d}
  {v : Channel d → VelocityL2 d}

theorem WeakGradient.channel_parts (h : WeakGradient u G) (hu : LocallyIntegrable u volume)
    (c : Channel d) (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ x, fieldComponent G c x * φ x) = -∫ x, u x * X c φ x := by
  rcases c with i|⟨i,j⟩
  · exact h.parts i φ hφ hk
  let p (k : Fin d) (x : Space d) := x k * φ x
  have sm (k : Fin d) : ContDiff ℝ ∞ (p k) := (contDiff_apply ℝ _ k).mul hφ
  have cp (k : Fin d) : HasCompactSupport (p k) := hk.mul_left (f := fun x => x k)
  have hleft (a b : Fin d) : Integrable (fun x => G x b * p a x) :=
    (h.locally b).integrable_smul_right_of_hasCompactSupport (sm a).continuous (cp a)
  have hright (a b : Fin d) : Integrable (fun x => u x * D b (p a) x) :=
    hu.integrable_smul_right_of_hasCompactSupport (smooth_D b (sm a)).continuous
      ((cp a).fderiv_apply ℝ (e b))
  have hl (x : Space d) : fieldComponent G (.inr (i,j)) x * φ x =
      G x j * p i x - G x i * p j x := by
    change (x i * G x j - x j * G x i) * φ x = _
    unfold p
    ring
  have hr (x : Space d) : u x * X (.inr (i,j)) φ x =
      u x * D j (p i) x - u x * D i (p j) x := by
    change u x * (x i * D j φ x - x j * D i φ x) = _
    unfold p
    rw [D_mul j x (contDiff_apply ℝ _ i) hφ,D_mul i x (contDiff_apply ℝ _ j) hφ,
      D_coord,D_coord]
    simp only [eq_comm (a := j) (b := i)]
    ring
  simp_rw [hl,hr]
  rw [integral_sub (hleft i j) (hleft j i),integral_sub (hright i j) (hright j i),
    h.parts j (p i) (sm i) (cp i),h.parts i (p j) (sm j) (cp j)]
  ring

theorem test_inner_integral (he : g =ᵐ[volume] u) (φ : VelocityTest d) :
    ⟪g,testL2 φ⟫ = ∫ x, u x * φ x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he,φ.coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0) volume] with x hx hy
  unfold testL2
  rw [Real.inner_apply,hx,hy,mul_comm]

theorem graphTest_apply (c : Channel d) (φ : VelocityTest d) (x : Space d) :
    graphTestDerivative c φ x = X c φ x := by
  rcases c with i|⟨i,j⟩
  · exact coordTest_apply i φ x
  · exact rotTest_apply i j φ x

theorem continuous_graphTest (c : Channel d) :
    Continuous (graphTestDerivative c : VelocityTest d → VelocityTest d) := by
  have hd (i : Fin d) : Continuous (coordTest i : VelocityTest d → VelocityTest d) :=
    (lineDerivOpCLM ℝ (VelocityTest d) (e i)).continuous
  rcases c with i|⟨i,j⟩
  · exact hd i
  · exact ((SchwartzMap.smulLeftCLM ℝ (fun x : Space d => x i)).continuous.comp (hd j)).sub
      ((SchwartzMap.smulLeftCLM ℝ (fun x : Space d => x j)).continuous.comp (hd i))

theorem WeakGradient.hasWeak (h : WeakGradient u G) (he : g =ᵐ[volume] u)
    (hv : ∀ c, v c =ᵐ[volume] fieldComponent G c) : HasWeakGraphDerivatives g v := by
  have hu := (memLp_congr_ae he |>.mp (Lp.memLp g)).locallyIntegrable (by norm_num)
  have ht : Continuous (testL2 : VelocityTest d → VelocityL2 d) :=
    (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure (Space d))).continuous
  intro c
  apply congrFun
  apply Continuous.ext_on (SchwartzMap.dense_hasCompactSupport :
    Dense {φ : VelocityTest d | HasCompactSupport ⇑φ})
    ((continuous_const.inner (𝕜 := ℝ) (ht.comp (continuous_graphTest c))).neg)
    (continuous_const.inner (𝕜 := ℝ) ht)
  intro φ hφ
  change -⟪g,testL2 (graphTestDerivative c φ)⟫ = ⟪v c,testL2 φ⟫
  rw [test_inner_integral he,test_inner_integral (hv c)]
  simp_rw [graphTest_apply]
  exact (h.channel_parts hu c φ (φ.smooth ⊤) hφ).symm

theorem weak_components (he : g =ᵐ[volume] u) (hw : HasWeakGraphDerivatives g v) :
    ∃ G, WeakGradient u G ∧ ∀ c, v c =ᵐ[volume] fieldComponent G c := by
  let G : VectorField d := fun x i => v (.inl i) x
  have hu := (memLp_congr_ae he |>.mp (Lp.memLp g)).locallyIntegrable (by norm_num)
  have hv (c : Channel d) := (Lp.memLp (v c)).locallyIntegrable (by norm_num)
  have hp (c : Channel d) (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
      (∫ x, v c x * φ x) = -∫ x, u x * X c φ x := by
    have h := (hw c (hk.toSchwartzMap hφ)).symm
    rw [test_inner_integral he,test_inner_integral (Filter.EventuallyEq.rfl :
      (v c : Space d → ℝ) =ᵐ[volume] ⇑(v c))] at h
    simp_rw [graphTest_apply] at h
    exact h
  have hg : WeakGradient u G := ⟨fun i => hv (.inl i),fun i => hp (.inl i)⟩
  refine ⟨G,hg,fun c => ae_eq_of_integral_contDiff_smul_eq (hv c) (hg.component_locally c) ?_⟩
  intro φ hφ hk
  simp only [smul_eq_mul,mul_comm (φ _)]
  rw [hp c φ hφ hk,hg.channel_parts hu c φ hφ hk]

end
end Landau.Velocity
