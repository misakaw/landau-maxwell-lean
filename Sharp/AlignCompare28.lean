module
public import Sharp.AlignWide28
public import Sharp.ShiftControl28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Align

open Landau.Dynamics Landau.Velocity.Atom

variable {P : Space d ≃L[ℝ] Space d} {j : Fin d} {x y w : Space d} {c z u v : ℝ}

variable [NeZero d]

def kernelEntropy (μ : Measure (Space d)) (t : ℝ) (x : Space d) :=
  entropyAt (tagLaw μ x 1) t

def Comparison (d : ℕ) [NeZero d] : Prop :=
  ∀ {μ : Measure (Space d)} {t δ : ℝ} {x y : Space d}, Standard μ →
    MinDiffusion μ δ → 0 < t → ∀ {E : Experiment d} {X Y : Records d → Space d},
    MeasurePreserving X E.P (tagLaw μ x 1 t) → MeasurePreserving Y E.P (tagLaw μ y 1 t) →
    ∀ J : Space d ≃ᵐ Space d, MeasurePreserving J volume volume →
    (∀ v w, r2 (J v-J w) = r2 (v-w)) →
    kernelEntropy μ t y - kernelEntropy μ t x ≤
      price d ((∫ p, r2 (Y p-J (X p)) ∂E.P) / bandClock d δ t)

theorem Comparison.large (hc : Comparison d) (E : Experiment d)
    (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hw : w j = 0) (hw' : r2 w ≤ 1) (ha : a ≠ 0) (z h : ℝ) :
    Shift.branch μ j t a w (z+h) - Shift.branch μ j t a w z ≤
      price d (factor d z h / a^2) := by
  let P := turn j w hw (angle t a h)
  have hp : Orthogonal P := turn_orthogonal hw _
  have hδ : MinDiffusion μ 0 := ⟨le_rfl,zero_le_one,hs.diffusivity_nonneg hd⟩
  let x := a • e j + (Real.sqrt t*z) • w
  let y := a • e j + (Real.sqrt t*(z+h)) • w
  have hj (v w : Space d) : r2 (P v-P w) = r2 (v-w) := by rw [← map_sub,hp.norm]
  exact (hc (E := E) hs hδ ht (point_law E μ ht.le x)
    (coupled_law E hp hd hs ht.le y) P.toHomeomorph.toMeasurableEquiv hp.unit_volume hj).trans
    (price_mono d (normalized_cost E hd hs hw hw' ht ht' ha z h))

theorem Comparison.wide (hc : Comparison d) (E : Experiment d)
    (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) (ht' : t ≤ 1/2)
    {δ K : ℝ} (hm : MinDiffusion μ δ) (hδ : 0 < δ) (hk : 0 ≤ K)
    (hm₆ : Shift.moment6 E.P (Shift.disturbance E μ t w) ≤ K*t^3)
    (hb : ∃ B, ∀ᵐ p ∂E.P, r2 (Shift.disturbance E μ t w p) ≤ B)
    (j : Fin d) (a z h : ℝ) :
    Shift.branch μ j t a w (z+h) - Shift.branch μ j t a w z ≤
      price d (h^2*(K+1)/(δ/t)) := by
  let x := a • e j + (Real.sqrt t*z) • w
  let v := (Real.sqrt t*h) • w
  let J := (Homeomorph.addRight v).toMeasurableEquiv
  have hj (p q : Space d) : r2 (J p-J q) = r2 (p-q) := by
    change r2 (p+v-(q+v)) = _
    rw [add_sub_add_right_eq_sub]
  have he : a • e j + (Real.sqrt t*(z+h)) • w = x + v := by
    rw [mul_add,add_smul,← add_assoc]
  unfold Shift.branch
  rw [he]
  exact (hc (E := E) hs hm ht (point_law E μ ht.le x)
    (point_law E μ ht.le (x+v)) J (measurePreserving_add_right volume v) hj).trans
    (price_mono d (wide_cost E hd ht ht' hm hδ hk hm₆ hb x h))

#print axioms Comparison.large
#print axioms Comparison.wide

end Align

end
end Landau.Sharp
