module
public import Sharp.PositiveEnvelope
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem integral_mul_cauchy_schwarz {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ ω, f ω * g ω ∂μ| ≤ Real.sqrt (∫ ω, f ω^2 ∂μ) * Real.sqrt (∫ ω, g ω^2 ∂μ) := by
  have hpq : (2:ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hf' : MemLp f (ENNReal.ofReal (2:ℝ)) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2:ℝ)) μ := by simpa using hg
  have hc := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hpq hf' hg'
  have hprod : Integrable (fun ω => f ω * g ω) μ := hf.integrable_mul hg
  have habs : |∫ ω, f ω * g ω ∂μ| ≤ ∫ ω, |f ω| * |g ω| ∂μ := by
    calc
      |∫ ω, f ω * g ω ∂μ| ≤ ∫ ω, |f ω * g ω| ∂μ := abs_integral_le_integral_abs
      _ = ∫ ω, |f ω| * |g ω| ∂μ := by
        apply integral_congr_ae
        filter_upwards with ω
        exact abs_mul _ _
  have hfSq : (∫ ω, |f ω| ^ (2:ℝ) ∂μ) = ∫ ω, f ω ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards with ω
    norm_num [Real.rpow_natCast, sq_abs]
  have hgSq : (∫ ω, |g ω| ^ (2:ℝ) ∂μ) = ∫ ω, g ω ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards with ω
    norm_num [Real.rpow_natCast, sq_abs]
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← hfSq, ← hgSq]
  exact habs.trans hc

theorem residual_score_square_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p z : Ω → ℝ} {C : ℝ} (hC : C ≠ 0)
    (hp : MemLp p 2 μ) (hz : MemLp z 2 μ)
    (hpz : (∫ ω, p ω * z ω ∂μ) = -1)
    (hz2 : (∫ ω, z ω ^ 2 ∂μ) = C) :
    (∫ ω, (p ω + z ω / C)^2 ∂μ) = (∫ ω, p ω ^ 2 ∂μ) - 1/C := by
  have hp2 : Integrable (fun ω => p ω^2) μ := hp.integrable_sq
  have hzSq : Integrable (fun ω => z ω^2) μ := hz.integrable_sq
  have hpzInt : Integrable (fun ω => p ω * z ω) μ := hp.integrable_mul hz
  have hfun : (fun ω => (p ω + z ω / C)^2) =
      (fun ω => p ω^2 + (2/C) * (p ω * z ω) + (1/C^2) * z ω^2) := by
    funext ω
    field_simp
    ring
  rw [hfun]
  calc
    (∫ ω, p ω ^ 2 + (2/C) * (p ω * z ω) + (1/C^2) * z ω ^ 2 ∂μ) =
        (∫ ω, p ω ^ 2 + (2/C) * (p ω * z ω) ∂μ) +
          (∫ ω, (1/C^2) * z ω ^ 2 ∂μ) := by
            exact integral_add (hp2.add (hpzInt.const_mul _)) (hzSq.const_mul _)
    _ = (∫ ω, p ω ^ 2 ∂μ) + (2/C) * (∫ ω, p ω * z ω ∂μ) +
          (1/C^2) * (∫ ω, z ω ^ 2 ∂μ) := by
            rw [integral_add hp2 (hpzInt.const_mul _), integral_const_mul, integral_const_mul]
    _ = (∫ ω, p ω ^ 2 ∂μ) - 1/C := by rw [hpz, hz2]; field_simp [hC]; ring

theorem residual_pair_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p z h : Ω → ℝ} {C : ℝ}
    (hp : MemLp p 2 μ) (hz : MemLp z 2 μ) (hh : MemLp h 2 μ)
    (horth : (∫ ω, z ω * h ω ∂μ) = 0) :
    (∫ ω, p ω * h ω ∂μ) = ∫ ω, (p ω + z ω / C) * h ω ∂μ := by
  have hpH := hp.integrable_mul hh
  have hzH := hz.integrable_mul hh
  have hres : (fun ω => (p ω + z ω/C)*h ω) =
      (fun ω => p ω*h ω + (1/C)*(z ω*h ω)) := by
    funext ω
    ring
  have hright : (∫ ω, (p ω + z ω/C) * h ω ∂μ) =
      (∫ ω, p ω*h ω ∂μ) + (1/C)*(∫ ω, z ω*h ω ∂μ) := by
    calc
      (∫ ω, (p ω + z ω/C) * h ω ∂μ) =
          ∫ ω, p ω*h ω + (1/C)*(z ω*h ω) ∂μ := by
            apply integral_congr_ae
            filter_upwards with ω
            exact congrFun hres ω
      _ = (∫ ω, p ω*h ω ∂μ) + (1/C)*(∫ ω, z ω*h ω ∂μ) := by
        calc
          _ = (∫ ω, p ω*h ω ∂μ) + (∫ ω, (1/C)*(z ω*h ω) ∂μ) :=
            integral_add hpH (hzH.const_mul _)
          _ = _ := by rw [integral_const_mul]
  rw [hright, horth]
  simp

private theorem response_control {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p z h : Ω → ℝ} {C a b : ℝ}
    (hp : MemLp p 2 μ) (hz : MemLp z 2 μ) (hh : MemLp h 2 μ)
    (hpz : (∫ ω, p ω * z ω ∂μ) = -1)
    (horth : (∫ ω, h ω * z ω ∂μ) = 0)
    (hb : |∫ ω, (p ω + z ω / C) * h ω ∂μ| ≤ b) :
    -(a+b) ≤ ∫ ω, p ω * (h ω + a*z ω) ∂μ := by
  have ho : (∫ ω, z ω * h ω ∂μ) = 0 := by simpa only [mul_comm] using horth
  have hfun : (fun ω => p ω * (h ω + a*z ω)) =
      fun ω => p ω*h ω + a*(p ω*z ω) := by funext ω; ring
  have h₁ : Integrable (fun ω => p ω * h ω) μ := hp.integrable_mul hh
  have h₂ : Integrable (fun ω => a*(p ω * z ω)) μ := (hp.integrable_mul hz).const_mul _
  rw [hfun, integral_add h₁ h₂,
    integral_const_mul, hpz, residual_pair_eq (C := C) hp hz hh ho]
  linarith only [(abs_le.mp hb).1]

theorem information_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℕ}
    {p₀ z h : Ω → ℝ} {pᵢ y j : Fin q → Ω → ℝ}
    {C E Ipar Iperp P Q x A₀ D₀ Jinfo : ℝ}
    (hq : 0 < q) (hC : 0 < C) (hE : 0 < E)
    (hp₀ : MemLp p₀ 2 μ) (hz : MemLp z 2 μ) (hh : MemLp h 2 μ)
    (hpᵢ : ∀ i, MemLp (pᵢ i) 2 μ) (hy : ∀ i, MemLp (y i) 2 μ)
    (hj : ∀ i, MemLp (j i) 2 μ)
    (hp₀sq : (∫ ω, p₀ ω ^ 2 ∂μ) ≤ Ipar)
    (hpᵢsq : ∀ i, (∫ ω, (pᵢ i ω)^2 ∂μ) ≤ Iperp)
    (hzsq : (∫ ω, z ω ^ 2 ∂μ) = C)
    (hysq : ∀ i, (∫ ω, (y i ω)^2 ∂μ) = E)
    (hp₀z : (∫ ω, p₀ ω * z ω ∂μ) = -1)
    (hpᵢy : ∀ i, (∫ ω, pᵢ i ω * y i ω ∂μ) = -1)
    (hhz : (∫ ω, h ω * z ω ∂μ) = 0)
    (hjy : ∀ i, (∫ ω, j i ω * y i ω ∂μ) = 0)
    (hhsq : (∫ ω, h ω ^ 2 ∂μ) ≤ P)
    (hjsq : ∀ i, (∫ ω, (j i ω)^2 ∂μ) ≤ Q)
    (hbalance : x*Jinfo = -((∫ ω, p₀ ω * (h ω + A₀*z ω) ∂μ) +
      ∑ i : Fin q, ∫ ω, pᵢ i ω * (j i ω + D₀*y i ω) ∂μ)) :
    0 ≤ Ipar-1/C ∧ 0 ≤ Iperp-1/E ∧ 0 ≤ P ∧ 0 ≤ Q ∧
    x*Jinfo ≤ A₀ + (q:ℝ)*D₀ +
      Real.sqrt ((Ipar-1/C)*P) + (q:ℝ)*Real.sqrt ((Iperp-1/E)*Q) := by
  have hCne : C ≠ 0 := ne_of_gt hC
  have hEne : E ≠ 0 := ne_of_gt hE
  let r₀ : Ω → ℝ := fun ω => p₀ ω + z ω/C
  let rᵢ : Fin q → Ω → ℝ := fun i ω => pᵢ i ω + y i ω/E
  have hr₀ : MemLp r₀ 2 μ := by
    change MemLp (fun ω => p₀ ω + z ω/C) 2 μ
    convert hp₀.add (hz.const_mul C⁻¹) using 1
    ext ω
    simp [div_eq_mul_inv, mul_comm]
  have hrᵢ : ∀ i, MemLp (rᵢ i) 2 μ := by
    intro i
    change MemLp (fun ω => pᵢ i ω + y i ω/E) 2 μ
    convert (hpᵢ i).add ((hy i).const_mul E⁻¹) using 1
    ext ω
    simp [div_eq_mul_inv, mul_comm]
  have hr₀sq : (∫ ω, r₀ ω ^ 2 ∂μ) ≤ Ipar-1/C := by
    rw [show (∫ ω, r₀ ω ^ 2 ∂μ) = ∫ ω, (p₀ ω+z ω/C)^2 ∂μ by rfl,
      residual_score_square_eq hCne hp₀ hz hp₀z hzsq]
    linarith
  have hrᵢsq : ∀ i, (∫ ω, (rᵢ i ω)^2 ∂μ) ≤ Iperp-1/E := by
    intro i
    rw [show (∫ ω, (rᵢ i ω)^2 ∂μ) = ∫ ω, (pᵢ i ω+y i ω/E)^2 ∂μ by rfl,
      residual_score_square_eq hEne (hpᵢ i) (hy i) (hpᵢy i) (hysq i)]
    linarith [hpᵢsq i]
  have hR₀nonneg : 0 ≤ ∫ ω, r₀ ω ^ 2 ∂μ :=
    integral_nonneg_of_ae (ae_of_all _ fun ω => sq_nonneg (r₀ ω))
  have hRᵢnonneg : ∀ i, 0 ≤ ∫ ω, (rᵢ i ω)^2 ∂μ := fun i =>
    integral_nonneg_of_ae (ae_of_all _ fun ω => sq_nonneg (rᵢ i ω))
  have hIparnonneg : 0 ≤ Ipar-1/C := le_trans hR₀nonneg hr₀sq
  have hIperpnonneg : 0 ≤ Iperp-1/E := le_trans (hRᵢnonneg ⟨0, hq⟩) (hrᵢsq ⟨0, hq⟩)
  have hHsqnonneg : 0 ≤ ∫ ω, h ω^2 ∂μ :=
    integral_nonneg_of_ae (ae_of_all _ fun ω => sq_nonneg (h ω))
  have hR₀bound : |∫ ω, r₀ ω*h ω ∂μ| ≤ Real.sqrt ((Ipar-1/C)*P) := by
    have hc := integral_mul_cauchy_schwarz hr₀ hh
    have hmul := mul_le_mul hr₀sq hhsq hHsqnonneg hIparnonneg
    calc
      |∫ ω, r₀ ω*h ω ∂μ| ≤ Real.sqrt (∫ ω, r₀ ω^2 ∂μ) * Real.sqrt (∫ ω, h ω^2 ∂μ) := hc
      _ = Real.sqrt ((∫ ω, r₀ ω^2 ∂μ)*(∫ ω, h ω^2 ∂μ)) := by rw [Real.sqrt_mul hR₀nonneg]
      _ ≤ Real.sqrt ((Ipar-1/C)*P) := Real.sqrt_le_sqrt hmul
  have hRᵢbound : ∀ i, |∫ ω, rᵢ i ω*j i ω ∂μ| ≤ Real.sqrt ((Iperp-1/E)*Q) := by
    intro i
    have hc := integral_mul_cauchy_schwarz (hrᵢ i) (hj i)
    have hJsqnonneg : 0 ≤ ∫ ω, (j i ω)^2 ∂μ :=
      integral_nonneg_of_ae (ae_of_all _ fun ω => sq_nonneg (j i ω))
    have hmul := mul_le_mul (hrᵢsq i) (hjsq i) hJsqnonneg hIperpnonneg
    calc
      |∫ ω, rᵢ i ω*j i ω ∂μ| ≤ Real.sqrt (∫ ω, (rᵢ i ω)^2 ∂μ) * Real.sqrt (∫ ω, (j i ω)^2 ∂μ) := hc
      _ = Real.sqrt ((∫ ω, (rᵢ i ω)^2 ∂μ)*(∫ ω, (j i ω)^2 ∂μ)) := by rw [Real.sqrt_mul (hRᵢnonneg i)]
      _ ≤ Real.sqrt ((Iperp-1/E)*Q) := Real.sqrt_le_sqrt hmul
  refine ⟨hIparnonneg,hIperpnonneg,hHsqnonneg.trans hhsq,
    (integral_nonneg fun ω => sq_nonneg _).trans (hjsq ⟨0,hq⟩),?_⟩
  have h0 := response_control (a := A₀) (C := C) hp₀ hz hh hp₀z hhz hR₀bound
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    response_control (a := D₀) (C := E) (hpᵢ i) (hy i) (hj i) (hpᵢy i) (hjy i) (hRᵢbound i))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  rw [hbalance]
  linarith only [h0,ht]

end
end Landau.Sharp
