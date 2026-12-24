module

public import Landau.StrongDerivative

@[expose] public section

/-! Product and square rules for distributional gradients in L². -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {d : ℕ} {u w φ : Space d → ℝ} {G H : VectorField d}

theorem WeakGradient.mul_smooth (h : WeakGradient u G) (hu : LocallyIntegrable u volume)
    (hφ : ContDiff ℝ ∞ φ) :
    WeakGradient (fun x => u x * φ x) (fun x i => G x i * φ x + u x * D i φ x) := by
  refine ⟨fun i => ((h.locally i).mul_continuous hφ.continuous).add
    (hu.mul_continuous (smooth_D i hφ).continuous),?_⟩
  intro i ψ hψ hk
  have hψ' : HasCompactSupport (D i ψ) := hk.fderiv_apply ℝ _
  have hp : HasCompactSupport (fun x => φ x * ψ x) := hk.mul_left (f := φ)
  have hi : Integrable (fun x => G x i * (φ x * ψ x)) :=
    (h.locally i).integrable_smul_right_of_hasCompactSupport (hφ.mul hψ).continuous hp
  have hj : Integrable (fun x => u x * (D i φ x * ψ x)) :=
    hu.integrable_smul_right_of_hasCompactSupport ((smooth_D i hφ).mul hψ).continuous
      (hk.mul_left (f := D i φ))
  have hj' : Integrable (fun x => u x * (φ x * D i ψ x)) :=
    hu.integrable_smul_right_of_hasCompactSupport (hφ.mul (smooth_D i hψ)).continuous
      (hψ'.mul_left (f := φ))
  have he := h.parts i _ (hφ.mul hψ) hp
  simp_rw [fun x => D_mul i x hφ hψ,mul_add] at he
  rw [integral_add hj hj'] at he
  simp_rw [add_mul,mul_assoc]
  rw [integral_add hi hj]
  linarith only [he]

theorem WeakGradient.mul_test (h : WeakGradient u G) (hu : LocallyIntegrable u volume)
    (hφ : ContDiff ℝ ∞ φ) (_hc : HasCompactSupport φ) :
    WeakGradient (fun x => u x * φ x) (fun x i => G x i * φ x + u x * D i φ x) :=
  h.mul_smooth hu hφ

theorem mul_compact_mem (hu : MemLp u 2 volume) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) : MemLp (fun x => u x * φ x) 2 volume :=
  hu.fun_mul (hφ.memLp_of_hasCompactSupport (p := ⊤) hc)

theorem WeakGradient.product (h : WeakGradient u G) (k : WeakGradient w H)
    (hu : MemLp u 2 volume) (hw : MemLp w 2 volume)
    (hm : ∀ i, MemLp (fun x => G x i) 2 volume)
    (hn : ∀ i, MemLp (fun x => H x i) 2 volume) :
    WeakGradient (fun x => u x * w x) (fun x i => G x i * w x + u x * H x i) := by
  refine ⟨fun i => (((hm i).integrable_mul hw).add (hu.integrable_mul (hn i))).locallyIntegrable,?_⟩
  intro i φ hφ hc
  have hwφ := mul_compact_mem hw hφ.continuous hc
  have hnφ := mul_compact_mem (hn i) hφ.continuous hc
  have hwd := mul_compact_mem hw (smooth_D i hφ).continuous (hc.fderiv_apply ℝ _)
  have he := h.integrate_by_parts i
    (k.mul_test (hw.locallyIntegrable (by norm_num)) hφ hc) hu hwφ (hm i) (hnφ.add hwd)
  change (∫ x, u x * (H x i * φ x + w x * D i φ x)) + (∫ x, G x i * (w x * φ x)) = 0 at he
  simp_rw [mul_add] at he
  have h₁ : Integrable (fun x => u x * (H x i * φ x)) := hu.integrable_mul hnφ
  have h₂ : Integrable (fun x => u x * (w x * D i φ x)) := hu.integrable_mul hwd
  have h₃ : Integrable (fun x => G x i * (w x * φ x)) := (hm i).integrable_mul hwφ
  rw [integral_add h₁ h₂] at he
  simp_rw [add_mul,mul_assoc]
  rw [integral_add h₃ h₁]
  linarith only [he]

theorem WeakGradient.square (h : WeakGradient u G) (hg : MemLp u 2 volume)
    (hm : ∀ i, MemLp (fun x => G x i) 2 volume) :
    WeakGradient (fun x => (u x)^2) (fun x i => 2 * u x * G x i) := by
  have he (x : Space d) (i : Fin d) : 2 * u x * G x i = G x i * u x + u x * G x i := by ring
  simp_rw [sq,he]
  exact h.product h hg hg hm hm

theorem WeakGradient.square_parts (h : WeakGradient u G) (hg : MemLp u 2 volume)
    (hm : ∀ i, MemLp (fun x => G x i) 2 volume)
    (i : Fin d) (ψ : Space d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ x, 2 * u x * G x i * ψ x) = -∫ x, (u x)^2 * D i ψ x :=
  (h.square hg hm).parts i ψ hψ hc

end
end Landau.Velocity
