module
public import Sharp.AngleLaw28Kernel
public import Sharp.AngleLaw28FourierLaw
public import Sharp.Arc28Physical
public import Landau.TaggedScaling
public import Landau.LinearMoments
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AngleLaw28
open Landau.Dynamics Landau.Velocity.Atom

/-- The noncentral physical position obtained by applying the complex
coefficient stored in an `Arc.State` to an arbitrary initial velocity. -/
abbrev noncentralMean (z : Space 2) (w : Arc.State) : Space 2 := Arc.rotate z w

theorem phase_noncentralMean (k z : Space 2) (w : Arc.State) :
    phase k (noncentralMean z w) =
      k 0*(z 0*w .zr-z 1*w .zi)+k 1*(z 0*w .zi+z 1*w .zr) := by
  simp [phase,noncentralMean,Arc.rotate]

/-- Pairing the transported physical mean with a frequency is the same as
pulling that frequency back through the signed angular step. -/
theorem phase_noncentral_track_succ (q : ℝ) (N i : ℕ)
    (σ : BoolPattern i) (b : Bool) (z k : Space 2) :
    phase k (noncentralMean z (Arc.track q N (i+1) (Fin.cons b σ))) =
      phase (Arc.angleFrequencyStep (1-Arc.lost q N i) b k)
        (noncentralMean z (Arc.track q N i σ)) := by
  let h := Arc.lost q N i
  let v := 1-h
  let e := -Arc.boolSign b*Arc.sine h
  let w := Arc.track q N i σ
  have htrack : Arc.track q N (i+1) (Fin.cons b σ) =
      Arc.step (Arc.clock q N i) h e w := by
    simp [Arc.track,h,e,w]
  have hzr : (Arc.track q N (i+1) (Fin.cons b σ)) .zr =
      v^2*w .zr+Arc.boolSign b*v*Arc.sine h*w .zi := by
    rw [htrack]
    have hh := (Arc.first_step (Arc.clock q N i) v e w).1
    have hv : 1-v = h := by dsimp [v]; ring
    rw [hv] at hh
    rw [hh]
    dsimp [e]
    ring
  have hzi : (Arc.track q N (i+1) (Fin.cons b σ)) .zi =
      v^2*w .zi-Arc.boolSign b*v*Arc.sine h*w .zr := by
    rw [htrack]
    have hh := (Arc.first_step (Arc.clock q N i) v e w).2
    have hv : 1-v = h := by dsimp [v]; ring
    rw [hv] at hh
    rw [hh]
    dsimp [e]
    ring
  have hsine : Arc.sine h = Real.sqrt (1-v^2) := by
    dsimp [h,v]
    exact Arc.sine_lost_eq q N i
  rw [phase_noncentralMean,phase_noncentralMean]
  rw [show Arc.angleFrequencyStep (1-Arc.lost q N i) b k 0 =
      v^2*k 0-Arc.boolSign b*v*Real.sqrt (1-v^2)*k 1 by
        exact (Arc.angleFrequencyStep_eq v b k).1,
    show Arc.angleFrequencyStep (1-Arc.lost q N i) b k 1 =
      v^2*k 1+Arc.boolSign b*v*Real.sqrt (1-v^2)*k 0 by
        exact (Arc.angleFrequencyStep_eq v b k).2]
  rw [hzr,hzi,hsine]
  dsimp [w,v,h]
  ring

/-- Full conditional Fourier transform: unlike the centered kernel factor,
this includes the pathwise physical mean for every initial point `z`. -/
def noncentralPathFourier (q δ : ℝ) (N i : ℕ) (σ : BoolPattern i)
    (z k : Space 2) : ℂ :=
  Complex.exp (Complex.I * (phase k
      (noncentralMean z (Arc.track q N i σ)) : ℂ)) *
    Arc.kernelPathFourier q δ N i σ k

theorem noncentralPathFourier_succ (q δ : ℝ) (N i : ℕ)
    (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N)
    (σ : BoolPattern i) (b : Bool) (z k : Space 2) :
    noncentralPathFourier q δ N (i+1) (Fin.cons b σ) z k =
      gaussianFourierFactor
        (angularNoiseCovariance (1-Arc.lost q N i) ((Arc.clock q N i)^8) δ) k *
        noncentralPathFourier q δ N i σ z
          (Arc.angleFrequencyStep (1-Arc.lost q N i) b k) := by
  unfold noncentralPathFourier
  rw [Arc.kernelPathFourier_succ q δ N i hq hN σ b k]
  rw [phase_noncentral_track_succ q N i σ b z k]
  ring

/-- Uniform sign averaging gives the exact noncentral finite Gaussian-mixture
Fourier recursion. -/
def noncentralPrefixFourier (q δ : ℝ) (N i : ℕ) (z k : Space 2) : ℂ :=
  patternMean (fun σ : BoolPattern i => noncentralPathFourier q δ N i σ z k)

theorem noncentralPrefixFourier_zero (q δ : ℝ) (N : ℕ)
    (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) (z k : Space 2) :
    noncentralPrefixFourier q δ N 0 z k =
      Complex.exp (Complex.I * (phase k z : ℂ)) := by
  classical
  unfold noncentralPrefixFourier
  have hm : noncentralMean z Arc.initial = z := by
    ext i
    fin_cases i <;> simp [noncentralMean,Arc.rotate,Arc.initial]
  have hc : Arc.clock q N 0 = 1 := Arc.clock_start hq hN
  have hcov : Arc.gaussianSymFactor (Arc.mat 0 δ Arc.initial) k = 1 := by
    unfold Arc.gaussianSymFactor
    rw [Arc.mat_initial]
    simp
  have hpath (σ : BoolPattern 0) :
      noncentralPathFourier q δ N 0 σ z k =
        Complex.exp (Complex.I * (phase k z : ℂ)) := by
    unfold noncentralPathFourier
    rw [show Arc.track q N 0 σ = Arc.initial by rfl,hm]
    have hcov' : Arc.gaussianSymFactor
        (Arc.mat (1-(Arc.clock q N 0)^2) δ Arc.initial) k = 1 := by
      rw [hc]
      simpa using hcov
    unfold Arc.kernelPathFourier
    rw [show Arc.track q N 0 σ = Arc.initial by rfl]
    rw [hcov']
    simp
  have hfun : (fun σ : BoolPattern 0 => noncentralPathFourier q δ N 0 σ z k) =
      (fun _ => Complex.exp (Complex.I * (phase k z : ℂ))) := by
    funext σ
    exact hpath σ
  rw [hfun]
  simp [patternMean]

theorem noncentralPrefixFourier_succ (q δ : ℝ) (N i : ℕ)
    (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) (z k : Space 2) :
    noncentralPrefixFourier q δ N (i+1) z k =
      fourierStep (1-Arc.lost q N i)
        (angularNoiseCovariance (1-Arc.lost q N i) ((Arc.clock q N i)^8) δ)
        (noncentralPrefixFourier q δ N i z) k := by
  classical
  unfold noncentralPrefixFourier
  rw [patternMean_succ]
  have htrue : (fun σ : BoolPattern i =>
      noncentralPathFourier q δ N (i+1) (Fin.cons true σ) z k) =
      (fun σ => gaussianFourierFactor
        (angularNoiseCovariance (1-Arc.lost q N i) ((Arc.clock q N i)^8) δ) k *
        noncentralPathFourier q δ N i σ z
          (Arc.angleFrequencyStep (1-Arc.lost q N i) true k)) := by
    funext σ
    exact noncentralPathFourier_succ q δ N i hq hN σ true z k
  have hfalse : (fun σ : BoolPattern i =>
      noncentralPathFourier q δ N (i+1) (Fin.cons false σ) z k) =
      (fun σ => gaussianFourierFactor
        (angularNoiseCovariance (1-Arc.lost q N i) ((Arc.clock q N i)^8) δ) k *
        noncentralPathFourier q δ N i σ z
          (Arc.angleFrequencyStep (1-Arc.lost q N i) false k)) := by
    funext σ
    exact noncentralPathFourier_succ q δ N i hq hN σ false z k
  rw [htrue,hfalse,patternMean_const_mul,patternMean_const_mul]
  unfold fourierStep
  ring

/-- The actual tag started from any physical velocity is a genuine linear
law. No centering condition is imposed on `z`. -/
theorem tagLaw_linear (μ : Measure (Space 2)) (z : Space 2)
    (hμ : Standard μ) : LinearLaw (prescribed μ) (tagLaw μ z 1) := by
  change LinearLaw (prescribed μ) ((Landau.Velocity.Walk.physical μ).curve
    (Measure.dirac z) 1)
  exact (Landau.Velocity.Walk.physical_affine μ).controlled.linearLaw
    (dirac_second z) one_pos (by omega)
    (fun t ht _ hφ => maxwell_op (by omega) _
      (hμ.prescribed_allowed (by omega) ht) hφ)

theorem tagLaw_cosine_fourier_balance (μ : Measure (Space 2)) (z k : Space 2)
    (hμ : Standard μ) {t : ℝ} (ht : 0 ≤ t) :
    cosineCharacteristic (tagLaw μ z 1) k t - cosineCharacteristic (tagLaw μ z 1) k 0 =
      ∫ s in Icc (0:ℝ) t,
        cosineGenerator (prescribed μ) (tagLaw μ z 1) k s := by
  exact cosine_fourier_weak (tagLaw_linear μ z hμ)
    (fun s hs => hμ.prescribed_allowed (by omega) hs) k ht

theorem tagLaw_sine_fourier_balance (μ : Measure (Space 2)) (z k : Space 2)
    (hμ : Standard μ) {t : ℝ} (ht : 0 ≤ t) :
    sineCharacteristic (tagLaw μ z 1) k t - sineCharacteristic (tagLaw μ z 1) k 0 =
      ∫ s in Icc (0:ℝ) t,
        sineGenerator (prescribed μ) (tagLaw μ z 1) k s := by
  exact sine_fourier_weak (tagLaw_linear μ z hμ)
    (fun s hs => hμ.prescribed_allowed (by omega) hs) k ht

/-- The actual tag's quadratic moment is continuous on physical time. This
is the moment input needed for a no-higher-moments tail argument. -/
theorem tagLaw_secondMoment_continuous (μ : Measure (Space 2)) (z : Space 2)
    (hμ : Standard μ) :
    ContinuousOn (fun t => ∫ x, r2 x ∂tagLaw μ z 1 t) (Ici (0:ℝ)) := by
  have h := tagLaw_linear μ z hμ
  exact LinearMoments.moment_continuous HighMoments.r2_polynomialMoment h (by omega)
    (fun i t ht => LinearMoments.prescribed_abs_le_two
      (ν := fun _ : ℝ => μ) hμ (by omega) i ht)

def frequencyEnergy (k : Space 2) : ℝ := k 0^2+k 1^2

theorem angleFrequencyStep_energy (v : ℝ) (b : Bool)
    (hv : v ∈ Icc (0:ℝ) 1) (k : Space 2) :
    frequencyEnergy (Arc.angleFrequencyStep v b k) = v^2*frequencyEnergy k := by
  obtain ⟨h0,h1⟩ := Arc.angleFrequencyStep_eq v b k
  unfold frequencyEnergy
  rw [h0,h1]
  have hb := Arc.boolSign_sq b
  have hs : Real.sqrt (1-v^2)^2 = 1-v^2 :=
    Real.sq_sqrt (by nlinarith [hv.1,hv.2])
  have hcoef : v^4+(Arc.boolSign b*v*Real.sqrt (1-v^2))^2 = v^2 := by
    rw [show (Arc.boolSign b*v*Real.sqrt (1-v^2))^2 =
      Arc.boolSign b^2*v^2*Real.sqrt (1-v^2)^2 by ring, hb, hs]
    ring
  calc
    (v^2*k 0-Arc.boolSign b*v*Real.sqrt (1-v^2)*k 1)^2+
      (v^2*k 1+Arc.boolSign b*v*Real.sqrt (1-v^2)*k 0)^2 =
        (v^4+(Arc.boolSign b*v*Real.sqrt (1-v^2))^2)*(k 0^2+k 1^2) := by ring
    _ = v^2*(k 0^2+k 1^2) := by rw [hcoef]

theorem angleFrequencyStep_energy_le {v R : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    (k : Space 2) (hk : frequencyEnergy k ≤ R) :
    frequencyEnergy (Arc.angleFrequencyStep v true k) ≤ R := by
  rw [angleFrequencyStep_energy _ _ hv]
  calc
    v^2*frequencyEnergy k ≤ 1*frequencyEnergy k :=
      mul_le_mul_of_nonneg_right ((sq_le_one_iff₀ hv.1).2 hv.2)
        (by unfold frequencyEnergy; positivity)
    _ = frequencyEnergy k := by ring
    _ ≤ R := hk

/-- Each covariance increment is positive semidefinite in the parameter
range used by the physical angular scheme. -/
theorem angularNoiseCovariance_nonneg {v R δ : ℝ}
    (hv : v ∈ Icc (0:ℝ) 1) (hR : R ∈ Icc (0:ℝ) 1)
    (hδ : δ ∈ Icc (0:ℝ) 1) (i : Fin 2) :
    0 ≤ angularNoiseCovariance v R δ i := by
  have hx0 : 0 ≤ v^2 := sq_nonneg v
  have hx1 : v^2 ≤ 1 := (sq_le_one_iff₀ hv.1).2 hv.2
  have hc0 : 0 ≤ 1-v^2 := by linarith
  have hc1 : 0 ≤ v^2-v^8 := by
    have hp' : (v^2)^4 ≤ v^2 := pow_le_of_le_one hx0 hx1 (by norm_num)
    have hp : v^8 ≤ v^2 := by calc
      v^8 = (v^2)^4 := by ring
      _ ≤ v^2 := hp'
    nlinarith
  have hc2 : v^2-v^8 ≤ 3*(1-v^2) := by
    have hfac : v^2-v^8 = (1-v^2)*(v^2+v^4+v^6) := by ring
    have hpow2 : v^4 ≤ 1 := pow_le_one₀ hv.1 hv.2
    have hpow3 : v^6 ≤ 1 := pow_le_one₀ hv.1 hv.2
    rw [hfac]
    calc
      (1-v^2)*(v^2+v^4+v^6) ≤ (1-v^2)*3 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hc0
      _ = 3*(1-v^2) := by ring
  have hcoef0 : 0 ≤ (1-δ)*R := mul_nonneg (by linarith [hδ.2]) hR.1
  have hcoef1 : (1-δ)*R ≤ 1 := by
    calc
      (1-δ)*R ≤ 1*R := mul_le_mul_of_nonneg_right (by linarith [hδ.1]) hR.1
      _ ≤ 1 := by simpa using hR.2
  have hcor0 : 0 ≤ (1-δ)*R*(v^2-v^8) := mul_nonneg hcoef0 hc1
  have hcor1 : (1-δ)*R*(v^2-v^8) ≤ 3*(1-v^2) := by
    calc
      (1-δ)*R*(v^2-v^8) ≤ (1-δ)*R*(3*(1-v^2)) :=
        mul_le_mul_of_nonneg_left hc2 hcoef0
      _ = 3*((1-δ)*R)*(1-v^2) := by ring
      _ ≤ 3*(1-v^2) := by
        have h3 : 3*((1-δ)*R) ≤ 3 := by nlinarith [hcoef1]
        exact mul_le_mul_of_nonneg_right h3 hc0
  fin_cases i
  · simp [angularNoiseCovariance]
    nlinarith [hc0,hcor1]
  · simp [angularNoiseCovariance]
    nlinarith [hc0,hcor0]

theorem gaussianFourierFactor_norm_le {Q k : Space 2}
    (hQ : ∀ i, 0 ≤ Q i) : ‖gaussianFourierFactor Q k‖ ≤ 1 := by
  unfold gaussianFourierFactor
  have harg : 0 ≤ Q 0*k 0^2+Q 1*k 1^2 :=
    add_nonneg (mul_nonneg (hQ 0) (sq_nonneg (k 0)))
      (mul_nonneg (hQ 1) (sq_nonneg (k 1)))
  rw [Complex.norm_exp]
  simp only [Complex.ofReal_re]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- The one-step Fourier map is nonexpansive on any frequency ball for which
the angular pullbacks stay in that ball. -/
theorem fourierStep_nonexpansive {R ε v : ℝ} {Q : Space 2}
    (hv : v ∈ Icc (0:ℝ) 1) (hQ : ∀ i, 0 ≤ Q i)
    (f g : Space 2 → ℂ)
    (hfg : ∀ k, frequencyEnergy k ≤ R → ‖f k-g k‖ ≤ ε) :
    ∀ k, frequencyEnergy k ≤ R →
      ‖fourierStep v Q f k-fourierStep v Q g k‖ ≤ ε := by
  intro k hk
  have hk₁ : frequencyEnergy (Arc.angleFrequencyStep v true k) ≤ R :=
    angleFrequencyStep_energy_le hv k hk
  have hk₂ : frequencyEnergy (Arc.angleFrequencyStep v false k) ≤ R := by
    rw [angleFrequencyStep_energy _ _ hv]
    calc
      v^2*frequencyEnergy k ≤ frequencyEnergy k := by
        calc
          v^2*frequencyEnergy k ≤ 1*frequencyEnergy k :=
            mul_le_mul_of_nonneg_right ((sq_le_one_iff₀ hv.1).2 hv.2)
              (by unfold frequencyEnergy; positivity)
          _ = frequencyEnergy k := by ring
      _ ≤ R := hk
  have hfac := gaussianFourierFactor_norm_le hQ (k:=k)
  have hbound₁ := hfg (Arc.angleFrequencyStep v true k) hk₁
  have hbound₂ := hfg (Arc.angleFrequencyStep v false k) hk₂
  let u := Arc.angleFrequencyStep v true k
  let w := Arc.angleFrequencyStep v false k
  have hcalc :
      fourierStep v Q f k-fourierStep v Q g k =
        gaussianFourierFactor Q k * ((f u-g u+f w-g w)/2) := by
    unfold fourierStep
    dsimp [u,w]
    ring
  rw [hcalc,norm_mul]
  have hsum : ‖(f u-g u+f w-g w)/2‖ ≤ (‖f u-g u‖+‖f w-g w‖)/2 := by
    rw [show f u-g u+f w-g w = (f u-g u)+(f w-g w) by ring]
    rw [norm_div]
    norm_num
    exact div_le_div_of_nonneg_right
      (norm_add_le (f u-g u) (f w-g w)) (by norm_num)
  calc
    ‖gaussianFourierFactor Q k‖*‖(f u-g u+f w-g w)/2‖ ≤
        1*((‖f u-g u‖+‖f w-g w‖)/2) := mul_le_mul hfac hsum (by positivity) (by positivity)
    _ ≤ ε := by nlinarith [hbound₁,hbound₂]

end AngleLaw28
end
end Landau.Sharp
