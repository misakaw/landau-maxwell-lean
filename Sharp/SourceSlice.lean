module

public import Sharp.MatrixRate
public import Sharp.RateFromTrace

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Temperature of the regularized slice relative to the original initial
law. -/
def sourceTemperature {d : ℕ} (ν : Curve d) (n : ℕ) (i : Fin d) : ℝ :=
  (regR n)^2 * diagonal (ν 0) i + regS n

/-- For every regular Gaussian regularization of a genuine MomentFlow slice,
the matrix rate inequality gives the physical signed source. The same
calculation supplies the temperature trace and Cramér lower bounds used by
the DirectionalInput interface. -/
theorem physical_signed_source {d : ℕ} {ν : Curve d}
    (hd : 2 ≤ d) (hν : MomentFlow ν) {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (hreg : Regular (flowLog ν (regR n) (regS n) t)) :
    let u := flowLog ν (regR n) (regS n) t
    let q := order d
    let R := thermalFactor d t
    let T : Fin d → ℝ := sourceTemperature ν n
    let M := flowCoeff ν (regR n) (regS n)
    (∀ i, 0 ≤ T i) ∧
    (∑ i, T i = (d:ℝ)) ∧
    (∀ i, 1/(1-R+R*T i) ≤ info u i) ∧
    phi u (M t) q/2 + production u (M t) q + production u (M t) q^2/(d:ℝ) ≤
      ((d:ℝ)/q)*R/q*(∑ i, (3*T i-5/2)*info u i) := by
  dsimp only
  let u := flowLog ν (regR n) (regS n) t
  let q := order d
  let R := thermalFactor d t
  let T : Fin d → ℝ := sourceTemperature ν n
  let M := flowCoeff ν (regR n) (regS n)
  let r := regR n
  let s := regS n
  have hq : q = (d:ℝ)-1 := rfl
  have hqpos : 0 < q := order_pos hd
  have hrs : Rescaling r s := rescaling_reg n
  have hμ : Standard (ν 0) := hν.normal 0 le_rfl
  have hμt : Standard (ν t) := hν.normal t ht
  let _ := hμt.prob
  have huProb : IsProbabilityMeasure (law u) :=
    hμt.mixed_standard r hrs |>.prob
  let _ := huProb
  have hTnonneg (i : Fin d) : 0 ≤ T i := by
    unfold T sourceTemperature
    exact add_nonneg (mul_nonneg (sq_nonneg r) (hμ.diag_nonneg i)) hrs.2.1.le
  have hTsum : ∑ i, T i = (d:ℝ) := by
    unfold T sourceTemperature
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hμ.trace,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [hrs.2.2]
  have hTle (i : Fin d) : T i ≤ (d:ℝ) := by
    unfold T sourceTemperature
    have hd0 := hμ.second_bound i
    have hmix := mul_nonneg hrs.2.1.le (sub_nonneg.mpr hd0)
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    nlinarith [hμ.diag_nonneg i, hrs.2.1.le, hmix, hrs.2.2]
  have hMformula (i : Fin d) :
      M t i = 1+R*(1-T i)/q := by
    change r^2 * diffusivity (ν t) i + s = _
    rw [hν.prescribed_eq ht]
    unfold prescribed diffusivity T sourceTemperature thermalFactor
    have horder : order d = q := rfl
    rw [horder]
    have hdq : (d:ℝ)=q+1 := by linarith [hq]
    dsimp [R, thermalFactor]
    rw [hdq]
    field_simp [hqpos.ne']
    linear_combination (q + Real.exp (-(relaxationRate d * t))) * (hrs.2.2)
  have htemp (i : Fin d) :
      temp u i = 1-R+R*T i := by
    change temp (logMix (ν t) r s) i = _
    rw [hμt.mixed_temp i r hrs.2.1]
    unfold T sourceTemperature
    have hcov := hν.covariance_formula hμ.normalized ht i i
    have hcov' : Velocity.diagonal (ν t) i = 1-R+R*Velocity.diagonal (ν 0) i := by
      simpa [Velocity.diagonal] using hcov
    rw [hcov']
    linear_combination (1-R) * (hrs.2.2)
  have hIlower (i : Fin d) : 1/(1-R+R*T i) ≤ info u i := by
    rw [← htemp i]
    exact hreg.info_lower i
  have hRnonneg : 0 ≤ R := (thermalFactor_pos d t).le
  have hRle : R ≤ 1 := thermalFactor_le hd ht
  let a : ℝ := 1-R
  let b : ℝ := ((d:ℝ)/q)*R
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hp (i : Fin d) : 0 < M t i := by
    change 0 < r^2*diffusivity (ν t) i+s
    have hdiff := hμt.diffusivity_nonneg hd i
    nlinarith [hrs.2.1]
  have hMa (i : Fin d) : a ≤ M t i := by
    rw [hMformula i]
    dsimp [a]
    have hdT : (d:ℝ)-T i ≥ 0 := sub_nonneg.mpr (hTle i)
    have hqeq : (d:ℝ)-1=q := hq.symm
    have hnum : 0 ≤ 1-T i+q := by rw [← hqeq]; linarith [hTle i]
    calc
      1-R ≤ (1-R)+R*((1-T i+q)/q) := by
        have hn := mul_nonneg hRnonneg (div_nonneg hnum hqpos.le)
        linarith
      _ = 1+R*(1-T i)/q := by field_simp; ring
  have hMupper (i : Fin d) : M t i ≤ a+b := by
    rw [hMformula i]
    dsimp [a,b]
    have hT0 : 0 ≤ T i := hTnonneg i
    have hdq : (d:ℝ)=q+1 := by linarith [hq]
    have hratio : ((d:ℝ)/q)-1 = 1/q := by rw [hdq]; field_simp [hqpos.ne']; ring
    have hid : 1-R+(d:ℝ)/q*R = 1+R/q := by
      have heq : (d:ℝ)/q = 1+1/q := by linarith [hratio]
      rw [heq]
      ring
    have hformula : 1+R*(1-T i)/q = 1+R/q-R*T i/q := by
      field_simp [hqpos.ne']
      ring
    rw [hformula, hid]
    have hn : 0 ≤ R*T i/q := div_nonneg (mul_nonneg hRnonneg hT0) hqpos.le
    linarith
  have hcoeff : 3*((d:ℝ)/q)*(∑ i, (1-M t i)*info u i) +
        q*b*(∑ i, info u i)/(2*q^2) =
      ((d:ℝ)/q)*R/q*(∑ i, (3*T i-5/2)*info u i) := by
    calc
      _ = ∑ i, (3*((d:ℝ)/q)*(1-M t i)*info u i +
          q*b/(2*q^2)*info u i) := by
            calc
              _ = (∑ i, (1-M t i)*info u i)*(3*((d:ℝ)/q)) +
                    (∑ i, info u i)*(q*b/(2*q^2)) := by ring
              _ = (∑ i, (1-M t i)*info u i*(3*((d:ℝ)/q))) +
                    (∑ i, info u i*(q*b/(2*q^2))) := by
                    rw [Finset.sum_mul, Finset.sum_mul]
              _ = ∑ i, ((1-M t i)*info u i*(3*((d:ℝ)/q)) +
                    info u i*(q*b/(2*q^2))) := by rw [Finset.sum_add_distrib]
              _ = ∑ i, (3*((d:ℝ)/q)*(1-M t i)*info u i +
                    q*b/(2*q^2)*info u i) := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    ring
      _ = ∑ i, (((d:ℝ)/q)*R/q*(3*T i-5/2)*info u i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hMformula i]
            dsimp [b]
            field_simp [hqpos.ne']
            ring
      _ = ((d:ℝ)/q)*R/q*(∑ i, (3*T i-5/2)*info u i) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
  have hregular := regular_rate (M t) q hd hreg hq ha hb hp hMa hMupper
  refine ⟨hTnonneg,hTsum,hIlower,?_⟩
  simpa [u, M, q, T, R] using hregular.trans_eq hcoeff

#print axioms physical_signed_source
end
end Landau.Sharp

