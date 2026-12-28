module
public import Sharp.Half28All
public import Sharp.Lift28Distance
public import Sharp.Beam28LineSharp
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Half

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {β : ℝ}

open Lift Landau.Sharp.Dual
variable {ξ : Curve 3} {w : Space 3} {ρ : Measure (Space 3)}

theorem far (hv : Weak ξ) (hn : Normalized (ξ 0)) (hw : Aligned (ξ 0) w)
    (hs : ∀ᵐ v ∂ξ 0, distance w v = 0 ∨ Real.sqrt 3/2 ≤ distance w v)
    (ht : 0 < t) : ScaledD ξ t ≤ 4 :=
  all_times hv hn ⟨w,hw,sparse hn hw.1 hs⟩ ht

theorem transverse_nonneg (ρ : Measure (Space 3)) (hw : r2 w = 1) :
    0 ≤ Thin.transverse ρ w := by
  apply integral_nonneg
  intro v
  change 0 ≤ r2 v - (vdot w v)^2
  rw [← Lift.distance_sq hw v]
  exact sq_nonneg _

theorem line_condition (hn : Normalized ρ) (hw : r2 w = 1)
    (hz : Thin.transverse ρ w = 0) : Condition ρ := by
  have hm : MemLp (fun v => vdot w v) 2 ρ :=
    memLp_finsetSum Finset.univ (f := fun i (v : Space 3) => w i * v i)
      (fun i _ => (hn.velocity i).const_mul _)
  have hi : Integrable (fun v => r2 v - (vdot w v)^2) ρ :=
    hn.toSecondMoments.total.integrable.sub hm.integrable_sq
  have hp (v : Space 3) : 0 ≤ r2 v-(vdot w v)^2 := by
    rw [← Lift.distance_sq hw v]
    exact sq_nonneg _
  have he := (integral_eq_zero_iff_of_nonneg hp hi).mp hz
  refine ⟨w,⟨hw,fun u hu => hz.trans_le (transverse_nonneg ρ hu)⟩,sparse hn hw ?_⟩
  filter_upwards [he] with v hv
  left
  change r2 v - (vdot w v)^2 = 0 at hv
  simp [distance,hv]

def Bound (B : ℝ) : Prop :=
  ∀ ξ : Curve 3, Weak ξ → Normalized (ξ 0) → Condition (ξ 0) →
    ∀ t, 0 < t → ScaledD ξ t ≤ B

/-- Sharpness for the specified class of weak solutions. -/
theorem sharp : IsLeast {B : ℝ | Bound B} 4 := by
  refine ⟨fun _ hv hn hc _ ht => all_times hv hn hc ht,?_⟩
  intro B h
  apply Three.sharp_line.2
  intro ξ hv hn w hw hz t ht
  exact h ξ hv hn (line_condition hn hw hz) t ht

#print axioms far
#print axioms sharp

end Half

end
end Landau.Sharp
