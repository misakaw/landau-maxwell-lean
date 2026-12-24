module

public import Landau.FourierParts
public import Landau.NullJacobian

@[expose] public section

/-! The two Wirtinger energies agree for every H¹ field, by the integral
identity for the Jacobian of its real and imaginary parts. -/

namespace Landau.Fourier
open MeasureTheory Set Filter Topology Landau.Velocity
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {u : Field}

theorem coord_mem (ip : MemLp (plusOp u) 2 volume) (iq : MemLp (minusOp u) 2 volume)
    (i : Fin 2) : MemLp (fun x => fderiv ℝ u x (e i)) 2 volume := by
  fin_cases i
  · refine (memLp_congr_ae ?_).mp ((ip.add iq).const_smul (1/2:ℂ))
    refine ae_of_all _ fun x => ?_
    change (1/2:ℂ) * (plusOp u x + minusOp u x) = fderiv ℝ u x (e 0)
    unfold plusOp minusOp
    ring
  refine (memLp_congr_ae ?_).mp ((ip.sub iq).const_smul (-Complex.I/2))
  refine ae_of_all _ fun x => ?_
  change (-Complex.I/2) * (plusOp u x - minusOp u x) = fderiv ℝ u x (e 1)
  unfold plusOp minusOp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem weak_field (hu : Differentiable ℝ u)
    (cu : ∀ i, Continuous (fun x => fderiv ℝ u x (e i))) (L : ℂ →L[ℝ] ℝ) :
    WeakGradient (L ∘ u) (fun x i => L (fderiv ℝ u x (e i))) := by
  have hd := L.differentiable.comp hu
  refine ⟨fun i => (L.continuous.comp (cu i)).locallyIntegrable,?_⟩
  intro i φ hφ hc
  have he : (fun x => L (fderiv ℝ u x (e i))) = D i (L ∘ u) := by
    funext x
    rw [D,(L.hasFDerivAt.comp x (hu x).hasFDerivAt).fderiv]
    rfl
  have hk : HasCompactSupport (D i φ) := hc.fderiv_apply ℝ _
  have hi : Integrable (fun x => D i (L ∘ u) x * φ x) :=
    ((show Continuous (D i (L ∘ u)) from he ▸ (L.continuous.comp (cu i))).mul
      hφ.continuous).integrable_of_hasCompactSupport (hc.mul_left (f := D i (L ∘ u)))
  have hj : Integrable (fun x => (L ∘ u) x * D i φ x) :=
    (hd.continuous.mul (smooth_D i hφ).continuous).integrable_of_hasCompactSupport
      (hk.mul_left (f := L ∘ u))
  have hl : Integrable (fun x => (L ∘ u) x * φ x) :=
    (hd.continuous.mul hφ.continuous).integrable_of_hasCompactSupport (hc.mul_left (f := L ∘ u))
  have hm : (∫ x, (L ∘ u) x * D i φ x) = -∫ x, D i (L ∘ u) x * φ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := e i) (f := L ∘ u) (g := φ)
      hi hj hl (fun x _ => hd x) (fun x _ => hφ.differentiable (by simp) x)
  rw [hm,neg_neg,← he]

theorem norm_eq (hu : Differentiable ℝ u)
    (cu : ∀ i, Continuous (fun x => fderiv ℝ u x (e i)))
    (iu : MemLp u 2 volume) (ip : MemLp (plusOp u) 2 volume) (iq : MemLp (minusOp u) 2 volume) :
    (∫ x, ‖plusOp u x‖^2) = ∫ x, ‖minusOp u x‖^2 := by
  let R := fun x i => (fderiv ℝ u x (e i)).re
  let I := fun x i => (fderiv ℝ u x (e i)).im
  have hr : ∀ i, MemLp (fun x => R x i) 2 volume := fun i => (coord_mem ip iq i).re
  have hi : ∀ i, MemLp (fun x => I x i) 2 volume := fun i => (coord_mem ip iq i).im
  have hj : (∫ x, R x 1 * I x 0) = ∫ x, R x 0 * I x 1 :=
    (weak_field hu cu Complex.reCLM).null_jacobian 1 0
      (weak_field hu cu Complex.imCLM) iu.re iu.im hr hi
  have he : (fun x => ‖plusOp u x‖^2 - ‖minusOp u x‖^2) =
      fun x => 4 * (R x 1 * I x 0 - R x 0 * I x 1) := by
    funext x
    simp only [R,I,plusOp,minusOp,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,
      Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.I_mul_re,Complex.I_mul_im]
    ring
  have h1 : Integrable (fun x => R x 1 * I x 0) := (hr 1).integrable_mul (hi 0)
  have h2 : Integrable (fun x => R x 0 * I x 1) := (hr 0).integrable_mul (hi 1)
  apply sub_eq_zero.mp
  rw [← integral_sub ((memLp_two_iff_integrable_sq_norm ip.aestronglyMeasurable).mp ip)
    ((memLp_two_iff_integrable_sq_norm iq.aestronglyMeasurable).mp iq),he,integral_const_mul,
    integral_sub h1 h2,hj,sub_self,mul_zero]

end
end Landau.Fourier
