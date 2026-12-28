module
public import Sharp.PlaneCert28Strict
public import Sharp.BlurReduction28
public import Sharp.ScaleSwap28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneAxis

open Landau.Dynamics Landau.Velocity.Atom

/-- Linear terminal-time residuals. The comparison uses the beam at
coordinate zero only. No information estimate enters this definition. -/
def reference (i : Fin 2) (t : ℝ) :=
  clockResidual le_rfl (Beams.standard (0 : Fin 2)) t i
    (clockProjection (Moving.frame (0 : Fin 2)) t i)

def Compared (t : ℝ) : Prop :=
  t^2 * reference 0 t ≤ linPbar (chi t) (remainder t) ∧
  t^2 * reference 1 t ≤ linQbar (chi t) (remainder t)

theorem hot_reference (ht : 0 < t) (j : Fin 2) :
    clockResidual le_rfl (Beams.standard j) t j (clockProjection (Moving.frame j) t j) =
      reference 0 t := by
  rw [ScaleSwap.hot_residual_swap _ _ ht,reference,Blur.Plane.hot_project rfl,
    Blur.Plane.hot_project rfl]

theorem cold_reference (ht : 0 < t) {j i : Fin 2} (hi : i ≠ j) :
    clockResidual le_rfl (Beams.standard j) t i (clockProjection (Moving.frame j) t i) =
      reference 1 t := by
  rw [ScaleSwap.cold_residual_swap _ _ ht j i hi,reference,Blur.Plane.cold_project rfl hi,
    Blur.Plane.cold_project rfl (show (1 : Fin 2) ≠ 0 by decide)]

theorem Compared.short (ht : 0 < t) (h : t ≤ 1/10) (hb : Compared t) :
    Blur.Plane.ReferenceBounds t := by
  obtain ⟨hp,hq⟩ := hb
  rw [linPbar,rem_reconstruct ht] at hp
  rw [linQbar,rem_reconstruct ht] at hq
  have ha := mul_le_mul_of_nonneg_right h ht.le
  have h₁ : 31/5 - 22*t + 46*t^2 - 49*t^3 ≤ 31/5 := by
    linarith only [ha,ht,pow_pos ht 3]
  have h₂ : 11 - 40*t + 77*t^2 - 87*t^3 ≤ 11 := by
    linarith only [ha,ht,pow_pos ht 3]
  intro j
  constructor
  · rw [hot_reference ht]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    exact hp.trans ((mul_le_mul_of_nonneg_left h₁ (pow_nonneg ht.le 4)).trans_eq (by ring))
  intro i hi
  rw [cold_reference ht hi]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  exact hq.trans ((mul_le_mul_of_nonneg_left h₂ (pow_nonneg ht.le 3)).trans_eq (by ring))

theorem Compared.rescaled (ht : 0 < t) (hu : chi t ≤ 1/5) (hb : Compared t) :
    (chi t)^2 * reference 0 t ≤ linPactual (chi t) (remainder t) ∧
    (chi t)^2 * reference 1 t ≤ linQactual (chi t) (remainder t) := by
  have hx := chi_pos ht
  have hy : 0 < remainder t := by linarith [(rem_bounds ht hu).1]
  have hH : 0 < remH (chi t) (remainder t) := by rw [remH];positivity
  have he : rescaleK (chi t) (remainder t) = chi t/t :=
    physical_rescaleK hx.ne' hH.ne'
  rw [linPactual,linQactual,he]
  have he' : (chi t)^2 = (chi t/t)^2*t^2 := by field_simp
  rw [he',mul_assoc,mul_assoc ((chi t/t)^2) (t^2)]
  exact ⟨mul_le_mul_of_nonneg_left hb.1 (sq_nonneg _),
    mul_le_mul_of_nonneg_left hb.2 (sq_nonneg _)⟩

#print axioms Compared.short
#print axioms Compared.rescaled

end PlaneAxis

end
end Landau.Sharp
