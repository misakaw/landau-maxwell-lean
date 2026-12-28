module
public import Sharp.Arc28Tree
public import Sharp.Arc28Matrix
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}
variable {N : ℕ}

/-- Fourier transform of a centered Gaussian with the covariance encoded by
the symmetric matrix. -/
def gaussianSymFactor (P : Sym) (k : Space 2) : ℂ :=
  Complex.exp (((-P.form (k 0) (k 1)/2:ℝ):ℂ))

/-- The conditional Gaussian Fourier factor at one sign path. -/
def kernelPathFourier (q δ : ℝ) (N i : ℕ) (σ : BoolPattern i) (k : Space 2) : ℂ :=
  gaussianSymFactor (mat (1-(clock q N i)^2) δ (track q N i σ)) k

/-- The finite physical Gaussian mixture associated with the sign tree.
Each path contributes the centered Gaussian whose covariance is `mat` at
the terminal state. -/
def kernelPrefixFourier (q δ : ℝ) (N i : ℕ) (k : Space 2) : ℂ :=
  patternMean (fun σ : BoolPattern i => kernelPathFourier q δ N i σ k)

theorem boolSign_sq (b : Bool) : boolSign b^2 = 1 := by
  cases b <;> norm_num [boolSign]

theorem sine_lost_eq (q : ℝ) (N i : ℕ) :
    sine (lost q N i) = Real.sqrt (1-(1-lost q N i)^2) := by
  unfold sine
  congr 1
  ring

theorem lost_sine_sq (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) (i : ℕ) :
    (sine (lost q N i))^2 = 1-(1-lost q N i)^2 := by
  rw [sine_sq (lost_le hq hN i)]
  ring

theorem angularNoise_form (v R δ : ℝ) (k : Space 2) :
    angularNoiseCovariance v R δ 0*k 0^2 + angularNoiseCovariance v R δ 1*k 1^2 =
      (1-v^2-(1-δ)*R*(v^2-v^8)/3)*k 0^2+
        (1-v^2+(1-δ)*R*(v^2-v^8)/3)*k 1^2 := by
  simp [angularNoiseCovariance]

theorem gaussianNoise_eq (q v δ : ℝ) (k : Space 2) :
    gaussianFourierFactor (angularNoiseCovariance v (q^8) δ) k =
      Complex.exp (((-((1-v^2-(1-δ)*inject q v)*k 0^2+
        (1-v^2+(1-δ)*inject q v)*k 1^2)/2:ℝ):ℂ)) := by
  unfold gaussianFourierFactor
  congr 1
  simp [angularNoiseCovariance, inject]
  ring

theorem kernelPathFourier_succ (q δ : ℝ) (N i : ℕ)
    (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N)
    (σ : BoolPattern i) (b : Bool) (k : Space 2) :
    kernelPathFourier q δ N (i+1) (Fin.cons b σ) k =
      gaussianFourierFactor
        (angularNoiseCovariance (1-lost q N i) ((clock q N i)^8) δ) k *
        kernelPathFourier q δ N i σ (angleFrequencyStep (1-lost q N i) b k) := by
  let Q := clock q N i
  let h := lost q N i
  let v := 1-h
  let e := boolSign b*sine h
  let w := track q N i σ
  have hv : 1-v = h := by dsimp [v]; ring
  have hclock : clock q N (i+1) = Q*v := by
    rw [clock_step hq hN i]
  have htrack : track q N (i+1) (Fin.cons b σ) = step Q (1-v) (-e) w := by
    simp [track, Q, h, v, e, w, hv, boolSign]
  have he2 : e^2 = 1-v^2 := by
    dsimp [e,v,h]
    rw [mul_pow, boolSign_sq, lost_sine_sq hq hN i]
    ring
  have hroot : sine h = Real.sqrt (1-v^2) := by
    dsimp [h,v]
    exact sine_lost_eq q N i
  have heq : e = boolSign b*Real.sqrt (1-v^2) := by
    dsimp [e]
    rw [hroot]
  have hf0 : angleFrequencyStep v b k 0 = v^2*k 0-v*e*k 1 := by
    calc
      angleFrequencyStep v b k 0 = v^2*k 0-boolSign b*v*Real.sqrt (1-v^2)*k 1 :=
        (angleFrequencyStep_eq v b k).1
      _ = v^2*k 0-v*e*k 1 := by rw [heq]; ring
  have hf1 : angleFrequencyStep v b k 1 = v^2*k 1+v*e*k 0 := by
    calc
      angleFrequencyStep v b k 1 = v^2*k 1+boolSign b*v*Real.sqrt (1-v^2)*k 0 :=
        (angleFrequencyStep_eq v b k).2
      _ = v^2*k 1+v*e*k 0 := by rw [heq]; ring
  have hm := mat_step Q v e δ w (k 0) (k 1) he2
  unfold kernelPathFourier gaussianSymFactor
  rw [htrack, hclock, hm]
  rw [show clock q N i = Q by rfl, show track q N i σ = w by rfl]
  have hnoiseArg : angularNoiseCovariance (1-lost q N i) ((clock q N i)^8) δ =
      angularNoiseCovariance v (Q^8) δ := by simp [Q,v,h]
  rw [hnoiseArg, show 1-lost q N i = v by rfl]
  rw [gaussianNoise_eq Q v δ k]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  rw [hf0, hf1]
  ring

/-- Averaging the exact covariance recursion over the first (last physical)
sign gives the finite Gaussian-mixture Fourier recursion. -/
theorem kernelPrefixFourier_succ (q δ : ℝ) (N i : ℕ)
    (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) (k : Space 2) :
    kernelPrefixFourier q δ N (i+1) k =
      fourierStep (1-lost q N i)
        (angularNoiseCovariance (1-lost q N i) ((clock q N i)^8) δ)
        (kernelPrefixFourier q δ N i) k := by
  classical
  unfold kernelPrefixFourier
  rw [patternMean_succ]
  have htrue : (fun σ : BoolPattern i =>
      kernelPathFourier q δ N (i+1) (Fin.cons true σ) k) =
      (fun σ => gaussianFourierFactor
        (angularNoiseCovariance (1-lost q N i) ((clock q N i)^8) δ) k *
          kernelPathFourier q δ N i σ
            (angleFrequencyStep (1-lost q N i) true k)) := by
    funext σ
    exact kernelPathFourier_succ q δ N i hq hN σ true k
  have hfalse : (fun σ : BoolPattern i =>
      kernelPathFourier q δ N (i+1) (Fin.cons false σ) k) =
      (fun σ => gaussianFourierFactor
        (angularNoiseCovariance (1-lost q N i) ((clock q N i)^8) δ) k *
          kernelPathFourier q δ N i σ
            (angleFrequencyStep (1-lost q N i) false k)) := by
    funext σ
    exact kernelPathFourier_succ q δ N i hq hN σ false k
  rw [htrue, hfalse, patternMean_const_mul, patternMean_const_mul]
  unfold fourierStep
  ring

theorem patternMean_re {i : ℕ} (F : BoolPattern i → ℂ) :
    (patternMean F).re = uniform (fun σ => (F σ).re) := by
  classical
  have hc : (Fintype.card (BoolPattern i) : ℂ) =
      ((Fintype.card (BoolPattern i) : ℝ) : ℂ) := by norm_cast
  unfold patternMean uniform
  rw [hc, ← Complex.ofReal_inv, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum,
    Complex.im_sum, zero_mul, sub_zero]

theorem patternMean_im {i : ℕ} (F : BoolPattern i → ℂ) :
    (patternMean F).im = uniform (fun σ => (F σ).im) := by
  classical
  have hc : (Fintype.card (BoolPattern i) : ℂ) =
      ((Fintype.card (BoolPattern i) : ℝ) : ℂ) := by norm_cast
  unfold patternMean uniform
  rw [hc, ← Complex.ofReal_inv, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.im_sum,
    Complex.re_sum, zero_mul, add_zero]

/-- The tree-defined Fourier transform is the actual finite `process`
average of its conditional Gaussian Fourier transforms. -/
theorem kernelPrefixFourier_re (q δ : ℝ) (N i : ℕ) (k : Space 2) :
    (kernelPrefixFourier q δ N i k).re =
      process q N i (fun w =>
        (gaussianSymFactor (mat (1-(clock q N i)^2) δ w) k).re) := by
  rw [kernelPrefixFourier, patternMean_re]
  simp only [kernelPathFourier]
  rw [← track_eval q N i (fun w =>
    (gaussianSymFactor (mat (1-(clock q N i)^2) δ w) k).re)]

theorem kernelPrefixFourier_im (q δ : ℝ) (N i : ℕ) (k : Space 2) :
    (kernelPrefixFourier q δ N i k).im =
      process q N i (fun w =>
        (gaussianSymFactor (mat (1-(clock q N i)^2) δ w) k).im) := by
  rw [kernelPrefixFourier, patternMean_im]
  simp only [kernelPathFourier]
  rw [← track_eval q N i (fun w =>
    (gaussianSymFactor (mat (1-(clock q N i)^2) δ w) k).im)]

end Arc

end
end Landau.Sharp
