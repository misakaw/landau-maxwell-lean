module

public import Landau.FourierBridgeModes

@[expose] public section

namespace Landau.FourierBridge
open MeasureTheory
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem coeffField_differentiable (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℤ) :
    Differentiable ℝ (coeffField g n) := fun x =>
  (coeffField_hasFDerivAt g hg n x).differentiableAt

theorem Pmode_differentiable (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℤ) :
    Differentiable ℝ (Pmode g n) := by
  have heq := Pmode_eq_coeffField g hg n
  have hd := (coeffField_differentiable (Velocity.D 0 g) (Velocity.smooth_D 0 hg) (n + 1)).add
    ((coeffField_differentiable (Velocity.D 1 g) (Velocity.smooth_D 1 hg) (n + 1)).const_mul
      Complex.I)
  exact heq ▸ hd

theorem Pmode_coordDeriv_formula (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (n : ℤ) (x : Plane) (i : Fin 2) :
    fderiv ℝ (fun y => Pmode g n y) x (Velocity.e i) =
      fderiv ℝ (coeffField (Velocity.D 0 g) (n + 1)) x (Velocity.e i) +
        Complex.I * fderiv ℝ (coeffField (Velocity.D 1 g) (n + 1)) x (Velocity.e i) := by
  have heq := Pmode_eq_coeffField g hg n
  have h0 := coeffField_hasFDerivAt (Velocity.D 0 g) (Velocity.smooth_D 0 hg) (n + 1) x
  have h1 := coeffField_hasFDerivAt (Velocity.D 1 g) (Velocity.smooth_D 1 hg) (n + 1) x
  have hfun := congrArg (fun u : Plane → ℂ => fderiv ℝ u x (Velocity.e i)) heq
  let L0 : Plane →L[ℝ] ℂ := (period : ℝ)⁻¹ • ∫ θ in Set.Ioc 0 period,
    fderiv ℝ (fun y => modeIntegrand (Velocity.D 0 g) (n + 1) y θ) x ∂volume
  let L1 : Plane →L[ℝ] ℂ := (period : ℝ)⁻¹ • ∫ θ in Set.Ioc 0 period,
    fderiv ℝ (fun y => modeIntegrand (Velocity.D 1 g) (n + 1) y θ) x ∂volume
  have h0' : HasFDerivAt (coeffField (Velocity.D 0 g) (n + 1)) L0 x := by
    simpa only [L0] using h0
  have h1' : HasFDerivAt (coeffField (Velocity.D 1 g) (n + 1)) L1 x := by
    simpa only [L1] using h1
  calc
    fderiv ℝ (fun y => Pmode g n y) x (Velocity.e i) =
        fderiv ℝ (fun y => coeffField (Velocity.D 0 g) (n + 1) y +
          Complex.I * coeffField (Velocity.D 1 g) (n + 1) y) x (Velocity.e i) := hfun
    _ = _ := by
      have hsum := h0'.add (h1'.const_mul Complex.I)
      change fderiv ℝ (coeffField (Velocity.D 0 g) (n + 1) +
        (fun y => Complex.I * coeffField (Velocity.D 1 g) (n + 1) y)) x (Velocity.e i) = _
      rw [hsum.fderiv]
      rw [h0'.fderiv, h1'.fderiv]
      simp [smul_eq_mul]

theorem Pmode_coordDeriv_continuous (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (n : ℤ) (i : Fin 2) :
    Continuous (fun x => fderiv ℝ (fun y => Pmode g n y) x (Velocity.e i)) := by
  have h0 := coeffField_coordDeriv_continuous (Velocity.D 0 g) (Velocity.smooth_D 0 hg)
    (n + 1) i
  have h1 := coeffField_coordDeriv_continuous (Velocity.D 1 g) (Velocity.smooth_D 1 hg)
    (n + 1) i
  have hEq : (fun x => fderiv ℝ (fun y => Pmode g n y) x (Velocity.e i)) =
      fun x => fderiv ℝ (coeffField (Velocity.D 0 g) (n + 1)) x (Velocity.e i) +
        Complex.I * fderiv ℝ (coeffField (Velocity.D 1 g) (n + 1)) x (Velocity.e i) := by
    funext x
    exact Pmode_coordDeriv_formula g hg n x i
  rw [hEq]
  exact h0.add (continuous_const.mul h1)

theorem P2_contDiff (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (P2 g) := by
  unfold P2
  exact (P_contDiff (Velocity.D 0 g) (Velocity.smooth_D 0 hg)).add
    (contDiff_const.mul (P_contDiff (Velocity.D 1 g) (Velocity.smooth_D 1 hg)))

theorem P2_memLp (g : Plane → ℝ) (h : Velocity.FourierDomain 0 1 g) :
    MemLp (P2 g) 2 volume := by
  have h00 : MemLp (fun x : Plane => (Velocity.D 0 (Velocity.D 0 g) x : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' (h.hess 0 0)
  have h10 : MemLp (fun x : Plane => (Velocity.D 1 (Velocity.D 0 g) x : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' (h.hess 1 0)
  have h01 : MemLp (fun x : Plane => (Velocity.D 0 (Velocity.D 1 g) x : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' (h.hess 0 1)
  have h11 : MemLp (fun x : Plane => (Velocity.D 1 (Velocity.D 1 g) x : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' (h.hess 1 1)
  have hp0 : MemLp (P (Velocity.D 0 g)) 2 volume := by
    change MemLp (fun x => (Velocity.D 0 (Velocity.D 0 g) x : ℂ) +
      Complex.I * (Velocity.D 1 (Velocity.D 0 g) x : ℂ)) 2 volume
    exact h00.add (h10.const_mul Complex.I)
  have hp1 : MemLp (P (Velocity.D 1 g)) 2 volume := by
    change MemLp (fun x => (Velocity.D 0 (Velocity.D 1 g) x : ℂ) +
      Complex.I * (Velocity.D 1 (Velocity.D 1 g) x : ℂ)) 2 volume
    exact h01.add (h11.const_mul Complex.I)
  change MemLp (fun x => P (Velocity.D 0 g) x + Complex.I * P (Velocity.D 1 g) x) 2 volume
  exact hp0.add (hp1.const_mul Complex.I)

theorem P2mode_eq_complexCoeff (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℤ) :
    P2mode g n = complexCoeffField (P2 g) (n + 2) := by
  funext x
  have hP0 := P_contDiff (Velocity.D 0 g) (Velocity.smooth_D 0 hg)
  have hP1 := P_contDiff (Velocity.D 1 g) (Velocity.smooth_D 1 hg)
  calc
    P2mode g n x = Pmode (Velocity.D 0 g) (n + 1) x +
        Complex.I * Pmode (Velocity.D 1 g) (n + 1) x :=
      P2mode_eq_shifted_coeff g hg n x
    _ = complexCoeffField (P (Velocity.D 0 g)) (n + 2) x +
          Complex.I * complexCoeffField (P (Velocity.D 1 g)) (n + 2) x := by
      rw [(complexCoeffField_P_shift (Velocity.D 0 g) (Velocity.smooth_D 0 hg) (n + 2) x),
        (complexCoeffField_P_shift (Velocity.D 1 g) (Velocity.smooth_D 1 hg) (n + 2) x)]
      have h0 : (n + 2) - 1 = n + 1 := by omega
      rw [h0]
    _ = complexCoeffField (P2 g) (n + 2) x := by
      have htrace : complexTrace (P2 g) x = fun θ =>
          complexTrace (P (Velocity.D 0 g)) x θ +
            Complex.I * complexTrace (P (Velocity.D 1 g)) x θ := by
        funext θ
        rfl
      dsimp [complexCoeffField]
      rw [htrace]
      exact (modeCoeff_add_const_mul
        (complexTrace_continuous _ hP0.continuous x)
        (complexTrace_continuous _ hP1.continuous x) Complex.I (n + 2)).symm

theorem P2mode_continuous (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℤ) :
    Continuous (P2mode g n) := by
  rw [P2mode_eq_complexCoeff g hg n]
  exact complexCoeffField_continuous (P2 g) (P2_contDiff g hg) (n + 2)

theorem P2mode_memLp (g : Plane → ℝ) (h : Velocity.FourierDomain 0 1 g) (n : ℤ) :
    MemLp (P2mode g n) 2 volume := by
  rw [P2mode_eq_complexCoeff g h.smooth n]
  exact (memLp_two_iff_integrable_sq_norm
    (complexCoeffField_continuous (P2 g) (P2_contDiff g h.smooth) (n + 2)).aestronglyMeasurable).2
    (complexCoeffField_square_integrable (P2 g) (P2_contDiff g h.smooth)
      (P2_memLp g h) (n + 2))

end
end Landau.FourierBridge
