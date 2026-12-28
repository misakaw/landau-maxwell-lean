module
public import Sharp.Drift28Gauge
public import Sharp.Ray28Tag
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

namespace Delta

theorem backward_offset (hd : 2 ≤ d) (M : Space d) (u w : ℝ) (hf : ContDiff ℝ ∞ f)
    (x : Space d) :
    Velocity.backward (offset M u w) f x = Velocity.backward M f x + w/u * lap f x := by
  rw [backward_split hd _ hf,backward_split hd _ hf,heat_offset]
  ring

namespace Gauge

def matrix (G : Gauge) (A : Scheme d) (t : ℝ) := offset (A.M t) (A.u t) (G.H t)

theorem energy_eq (G : Gauge) (A : Scheme d) (hd : 2 ≤ d) (hu : 0 < A.u t)
    (hf : ContDiff ℝ ∞ f) :
    G.energy A t f = budget (G.matrix A t) (A.p t) (A.u t) f := by
  funext x
  rw [energy,Scheme.energy,budget,budget,matrix,backward_offset hd _ _ _ hf]
  field_simp
  ring

end Gauge
end Delta

open Landau.Velocity.Walk

namespace Ray

variable [NeZero d]

theorem at_zero (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (z v : Space d) :
    MeasurePreserving (Shift.clockRay E μ t z v 0) E.P (tagLaw μ z 1 t) := by
  simpa only [zero_smul,add_zero] using ray_law E hd hs ht z v 0

theorem velocity_lp (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (hr : Rich μ) (ht : 0 < t) (v : Space d) (i : Fin d) :
    MemLp (fun w => Shift.clockRayVelocity E μ t v w i) 2 E.P := by
  have he : Shift.clockRayVelocity E μ t v =
      fun w => Shift.clockRay E μ t 0 v 1 w - Shift.clockRay E μ t 0 v 0 w := by
    funext w
    rw [Shift.clockRay_path,sub_zero,one_smul]
  rw [he]
  have hh : ∀ b, MemLp (fun w => Shift.clockRay E μ t 0 v b w i) 2 E.P :=
    fun b => ((hr.tail _ _ ht).lp (Poly.variable i)).comp_measurePreserving (ray_law E hd hs ht 0 v b)
  exact (hh 1).sub (hh 0)

def terminal (E : Experiment d) (μ : Measure (Space d)) (z v : Space d)
    (t : ℝ) (f : Scalar d) :=
  workPair E.P f (Shift.clockRay E μ t z v 0) (Shift.clockRayVelocity E μ t v)

theorem terminal_poly (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (hr : Rich μ) (ht : 0 < t) (z v : Space d) (hf : Poly n f) :
    terminal E μ z v t f = action μ z v t f :=
  (action_pos E hd hs hr ht z v hf).deriv.symm

#print axioms Delta.Gauge.energy_eq
#print axioms terminal_poly

end Ray

end Dual

end
end Landau.Sharp
