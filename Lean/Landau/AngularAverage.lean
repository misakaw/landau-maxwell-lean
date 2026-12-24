module

public import Landau.Angular
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-! Integration of the angular square over the entire velocity law.
No disintegration in the radial variable is needed. -/

namespace Landau.Angular

open MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [IsProbabilityMeasure μ] {d : ℕ} (z : Ω → Jet d)

def averages : Moments where
  B := ∫ w, (z w).B ∂μ
  V := ∫ w, (z w).V ∂μ
  R := ∫ w, (z w).V^2 ∂μ
  C := ∫ w, (z w).D^2 ∂μ
  Y := ∫ w, (z w).D * (z w).V ∂μ
  T := ∫ w, (z w).T ∂μ

structure FiniteJet : Prop where
  b : Integrable (fun w => (z w).B) μ
  v : Integrable (fun w => (z w).V) μ
  r : Integrable (fun w => (z w).V^2) μ
  c : Integrable (fun w => (z w).D^2) μ
  y : Integrable (fun w => (z w).D * (z w).V) μ
  t : Integrable (fun w => (z w).T) μ

/-- The two weighted divergence integrals, expanded before integration.
The second uses Hg − (Δu)g, so third derivatives cancel. -/
structure Divergences (q : ℝ) : Prop where
  cubic : (∫ w, ((z w).D * (z w).V + 2*(z w).T + (z w).V^2) ∂μ) = 0
  second : (∫ w, ((z w).B + (q-1)*(z w).V - (z w).D^2 +
    (z w).T - (z w).D*(z w).V) ∂μ) = 0

/-- A direct variance calculation under a probability measure. -/
theorem jensen_real (u : Ω → ℝ) (hu : Integrable u μ)
    (hu₂ : Integrable (fun w => (u w)^2) μ) :
    (∫ w, u w ∂μ)^2 ≤ ∫ w, (u w)^2 ∂μ := by
  let m := ∫ w, u w ∂μ
  have hv : 0 ≤ ∫ w, ((u w)^2 - (2*m)*u w + m^2) ∂μ :=
    integral_nonneg fun w => by dsimp; linarith only [sq_nonneg (u w-m)]
  rw [integral_add (hu₂.sub' (hu.const_mul (2*m))) (integrable_const _),
    integral_sub hu₂ (hu.const_mul _), integral_const_mul, integral_const] at hv
  simp only [probReal_univ, one_smul] at hv
  unfold m at hv
  linarith only [hv]

variable {μ z}

omit [IsProbabilityMeasure μ] in
private theorem iadd {u v : Ω → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) :
    Integrable (fun w => u w + v w) μ := hu.add hv

omit [IsProbabilityMeasure μ] in
theorem FiniteJet.averaged_square (h : FiniteJet μ z) (hz : ∀ᵐ w ∂μ, (z w).Tangent)
    {q : ℝ} (hd : q = (d:ℝ)-1) (hq : 0 < q) (t : ℝ) :
    0 ≤ (averages μ z).B + (2*t)*(averages μ z).T + (t^2*(q-1)/q)*(averages μ z).R -
      (1/q)*(averages μ z).C - (2*t/q)*(averages μ z).Y := by
  have h₀ : 0 ≤ ∫ w, ((z w).B + (2*t)*(z w).T + (t^2*(q-1)/q)*((z w).V^2) -
      (1/q)*((z w).D^2) - (2*t/q)*((z w).D*(z w).V)) ∂μ :=
    integral_nonneg_of_ae (hz.mono fun w hw => (z w).tangent_square hw q hd hq t)
  have hb := iadd h.b (h.t.const_mul (2*t))
  have hr := iadd hb (h.r.const_mul (t^2*(q-1)/q))
  rw [integral_sub (hr.sub' (h.c.const_mul _)) (h.y.const_mul _),
    integral_sub hr (h.c.const_mul _), integral_add hb (h.r.const_mul _),
    integral_add h.b (h.t.const_mul _)] at h₀
  simp only [integral_const_mul] at h₀
  exact h₀

theorem FiniteJet.rules (h : FiniteJet μ z) (hz : ∀ᵐ w ∂μ, (z w).Tangent)
    {q : ℝ} (hd : q = (d:ℝ)-1) (hq : 0 < q) (hi : Divergences μ z q) :
    (averages μ z).Rules q := by
  have hv := hi.cubic
  have hs := hi.second
  rw [integral_add (iadd h.y (h.t.const_mul _)) h.r, integral_add h.y (h.t.const_mul _),
    integral_const_mul] at hv
  have hb := iadd h.b (h.v.const_mul (q-1))
  rw [integral_sub (iadd (hb.sub' h.c) h.t) h.y, integral_add (hb.sub' h.c) h.t,
    integral_sub hb h.c, integral_add h.b (h.v.const_mul _), integral_const_mul] at hs
  refine ⟨hv, ?_, jensen_real μ _ h.v h.r, h.averaged_square hz hd hq⟩
  dsimp only [averages]
  linarith only [hv,hs]

theorem integrated_dissipation (h : FiniteJet μ z) (hz : ∀ᵐ w ∂μ, (z w).Tangent)
    {q : ℝ} (hd : q = (d:ℝ)-1) (hq : 2 ≤ q) (hi : Divergences μ z q) :
    2*(averages μ z).J q + Coordinate.k q * ((averages μ z).J q)^2 ≤
    (averages μ z).K q :=
  (averages μ z).dissipation q hq (h.rules hz hd (by linarith) hi)

end
end Landau.Angular
