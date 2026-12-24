module

public import Landau.FourierBridge
public import Landau.FourierParts
public import Landau.FourierNorm
public import Landau.FourierReflection

@[expose] public section

namespace Landau.FourierBridge
open MeasureTheory
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem modeCoeff_reflect (f : ℝ → ℂ) (hf : ∀ θ, star (f θ) = f θ) (n : ℤ) :
    modeCoeff f (-n) = star (modeCoeff f n) := by
  rw [modeCoeff_eq_setIntegral, modeCoeff_eq_setIntegral]
  rw [star_smul]
  simp only [star_trivial, Complex.star_def]
  rw [← integral_conj]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro θ hθ
  simp only [neg_neg, smul_eq_mul]
  change AddCircle.fourier n (θ : AddCircle period) * f θ =
    star (AddCircle.fourier (-n) (θ : AddCircle period) * f θ)
  calc
    AddCircle.fourier n (θ : AddCircle period) * f θ =
        AddCircle.fourier n (θ : AddCircle period) * star (f θ) := by rw [hf θ]
    _ = star (AddCircle.fourier (-n) (θ : AddCircle period) * f θ) := by
      simp

theorem coeffField_reflect (g : Plane → ℝ) (n : ℤ) (x : Plane) :
    coeffField g (-n) x = star (coeffField g n x) := by
  exact modeCoeff_reflect (trace g x) (fun θ => by simp [trace]) n

theorem coeffField_reflect_fun (g : Plane → ℝ) (n : ℤ) :
    coeffField g (-n) = fun x => star (coeffField g n x) := by
  funext x
  exact coeffField_reflect g n x

theorem P_contDiff (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (P g) := by
  unfold P
  exact (Complex.ofRealCLM.contDiff.comp (Velocity.smooth_D 0 hg)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (Velocity.smooth_D 1 hg)))

theorem Q_contDiff (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (Q g) := by
  unfold Q
  exact (Complex.ofRealCLM.contDiff.comp (Velocity.smooth_D 0 hg)).sub
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (Velocity.smooth_D 1 hg)))

theorem P_memLp (g : Plane → ℝ) (h : Velocity.FourierDomain 0 1 g) :
    MemLp (P g) 2 volume := by
  have h0 : MemLp (fun x : Plane => (Velocity.D 0 g x : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' (h.grad 0)
  have h1 : MemLp (fun x : Plane => Complex.I * (Velocity.D 1 g x : ℂ)) 2 volume :=
    (Complex.ofRealCLM.comp_memLp' (h.grad 1)).const_mul Complex.I
  change MemLp (fun x => (Velocity.D 0 g x : ℂ) +
    Complex.I * (Velocity.D 1 g x : ℂ)) 2 volume
  exact h0.add h1

theorem Q_memLp (g : Plane → ℝ) (h : Velocity.FourierDomain 0 1 g) :
    MemLp (Q g) 2 volume := by
  have h0 : MemLp (fun x : Plane => (Velocity.D 0 g x : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' (h.grad 0)
  have h1 : MemLp (fun x : Plane => Complex.I * (Velocity.D 1 g x : ℂ)) 2 volume :=
    (Complex.ofRealCLM.comp_memLp' (h.grad 1)).const_mul Complex.I
  change MemLp (fun x => (Velocity.D 0 g x : ℂ) -
    Complex.I * (Velocity.D 1 g x : ℂ)) 2 volume
  exact h0.sub h1

theorem coeffField_memLp (g : Plane → ℝ) (h : Velocity.FourierDomain 0 1 g) (n : ℤ) :
    MemLp (coeffField g n) 2 volume := by
  have hi := coeffField_square_integrable g h.smooth h.l2 n
  exact (memLp_two_iff_integrable_sq_norm
    (coeffField_continuous g h.smooth n).aestronglyMeasurable).2 hi

theorem Pmode_eq_coeffField (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℤ) :
    Pmode g n = fun x => coeffField (Velocity.D 0 g) (n + 1) x +
      Complex.I * coeffField (Velocity.D 1 g) (n + 1) x := by
  funext x
  calc
    Pmode g n x = complexCoeffField (P g) (n + 1) x := by
      have hh := complexCoeffField_P_shift g hg (n + 1) x
      rw [show (n + 1) - 1 = n by omega] at hh
      exact hh.symm
    _ = _ := coeffField_P_linear g hg (n + 1) x

theorem Qmode_eq_coeffField (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℤ) :
    Qmode g n = fun x => coeffField (Velocity.D 0 g) (n - 1) x -
      Complex.I * coeffField (Velocity.D 1 g) (n - 1) x := by
  funext x
  calc
    Qmode g n x = complexCoeffField (Q g) (n - 1) x := by
      have hh := complexCoeffField_Q_shift g hg (n - 1) x
      rw [show (n - 1) + 1 = n by omega] at hh
      exact hh.symm
    _ = _ := coeffField_Q_linear g hg (n - 1) x

theorem Pmode_continuous (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℤ) :
    Continuous (Pmode g n) := by
  change Continuous (fun x => fderiv ℝ (coeffField g n) x (Velocity.e 0) +
    Complex.I * fderiv ℝ (coeffField g n) x (Velocity.e 1))
  exact (coeffField_coordDeriv_continuous g hg n 0).add
    (continuous_const.mul (coeffField_coordDeriv_continuous g hg n 1))

theorem Qmode_continuous (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℤ) :
    Continuous (Qmode g n) := by
  change Continuous (fun x => fderiv ℝ (coeffField g n) x (Velocity.e 0) -
    Complex.I * fderiv ℝ (coeffField g n) x (Velocity.e 1))
  exact (coeffField_coordDeriv_continuous g hg n 0).sub
    (continuous_const.mul (coeffField_coordDeriv_continuous g hg n 1))

theorem Pmode_memLp (g : Plane → ℝ) (h : Velocity.FourierDomain 0 1 g) (n : ℤ) :
    MemLp (Pmode g n) 2 volume := by
  have hP := complexCoeffField_square_integrable (P g) (P_contDiff g h.smooth)
    (P_memLp g h) (n + 1)
  have heq : complexCoeffField (P g) (n + 1) = Pmode g n := by
    calc
      complexCoeffField (P g) (n + 1) = Pmode g ((n + 1) - 1) := by
        funext x
        exact complexCoeffField_P_shift g h.smooth (n + 1) x
      _ = Pmode g n := by congr 1; omega
  rw [heq] at hP
  exact (memLp_two_iff_integrable_sq_norm
    (Pmode_continuous g h.smooth n).aestronglyMeasurable).2 hP

theorem Qmode_memLp (g : Plane → ℝ) (h : Velocity.FourierDomain 0 1 g) (n : ℤ) :
    MemLp (Qmode g n) 2 volume := by
  have hQ := complexCoeffField_square_integrable (Q g) (Q_contDiff g h.smooth)
    (Q_memLp g h) (n - 1)
  have heq : complexCoeffField (Q g) (n - 1) = Qmode g n := by
    calc
      complexCoeffField (Q g) (n - 1) = Qmode g ((n - 1) + 1) := by
        funext x
        exact complexCoeffField_Q_shift g h.smooth (n - 1) x
      _ = Qmode g n := by congr 1; omega
  rw [heq] at hQ
  exact (memLp_two_iff_integrable_sq_norm
    (Qmode_continuous g h.smooth n).aestronglyMeasurable).2 hQ

