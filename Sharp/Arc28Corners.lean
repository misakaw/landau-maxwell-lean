module
public import Sharp.Arc28Budget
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


open AngleMix TiltMixed PlaneHeat PlaneBlend

/-- The desired entropy limit for each fixed initial velocity.
The ordering puts the selected axis first in the finite Gaussian mixture. -/
def CornerLimit : Prop :=
  ∀ r : ℝ, 0 < r → scale r < 3/25 → ∀ y ∈ Ioc (0:ℝ) (3/5), ∀ j i : Fin 2, i ≠ j →
    ∀ l u : ℝ, Tendsto (fun n : ℕ => physicalEntropy (n+1) y (scale r) ![l,u]) atTop
      (𝓝 (entropyAt (PlaneTilt.kernel j (scale r*y) (l • e j + u • e i)) r))

variable {m : ℕ} {A : Cloud (Fin m) 2} {i j : Fin 2}

theorem off_eq (hj : i ≠ j) (V : Space 2) : Shift.off j V = V i • e i := by
  funext k
  fin_cases j <;> fin_cases i <;> fin_cases k <;> simp_all [Shift.off,e]

theorem label_shift (t : ℝ) (hr : 0 < r) (hj : i ≠ j) (V : Space 2) (b : ℝ) :
    label j t r V j • e j + b • Shift.off j (label j t r V) =
      V j • e j + (b*(V i/Real.sqrt (scale t))*Real.sqrt (scale r)) • e i := by
  have hv : label j t r V j = V j := by
    rw [label,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Shift.off_axis]
    simp [e]
  rw [hv,label_off,off_eq hj,smul_smul,smul_smul,Real.sqrt_div (scale_range hr).1.le]
  congr 2
  ring

theorem CornerLimit.total_limit (h : CornerLimit) (t : ℝ) (hr : 0 < r)
    (hx : scale r < 3/25) (hy : y ∈ Ioc (0:ℝ) (3/5)) (hj : i ≠ j)
    (A : Cloud (Fin m) 2) (b : ℝ) :
    Tendsto (fun n : ℕ => total A.p (axial A j) (lateral A i t) (n+1) y (scale r) b)
      atTop (𝓝 (energy A j t y r b)) := by
  unfold total PlaneBlend.energy
  apply tendsto_finsetSum
  intro k _
  apply Tendsto.const_mul
  rw [PlaneTilt.pointEntropy,label_shift t hr hj]
  exact h r hr hx y hy j i hj _ _

theorem CornerLimit.four (h : CornerLimit) (hr : r ∈ Ioo (0:ℝ) t)
    (hx : scale t < 3/25) (hy : y ∈ Ioc (0:ℝ) (3/5)) (hj : i ≠ j)
    (A : Cloud (Fin m) 2) (b : ℝ) :
    Tendsto (fun n : ℕ => TiltMixed.increment
      (total A.p (axial A j) (lateral A i t) (n+1) y) (scale r) (scale t) b)
      atTop (𝓝 (TiltMixed.increment (energy A j t y) r t b)) := by
  have ht := hr.1.trans hr.2
  have hu := h.total_limit t ht hx hy hj A
  have hv := h.total_limit t hr.1 ((scale_strict hr.2).trans hx) hy hj A
  exact ((hu 1).sub (hu b)).sub ((hv 1).sub (hv b))

#print axioms CornerLimit.four

end Arc

end
end Landau.Sharp
