module
public import Sharp.ShiftEven28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


variable [NeZero d] {j : Fin d} {x w : Space d} {E : Experiment d} {K : ℝ}

/-- The derivative is that of the entropy of the actual point kernel.
The only moment estimate in the bound concerns the common linear
response, whose law is independent of the initial point. -/
theorem branch_control (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hw : w j = 0) (a : ℝ) (hk : 0 ≤ K)
    (hm : moment6 E.P (disturbance E μ t w) ≤ K*t^3)
    (hb : ∃ B : ℝ, ∀ᵐ p ∂E.P, r2 (disturbance E μ t w p) ≤ B) :
    ∃ G A : ℝ → ℝ, Control (branch μ j t a w) G A (quota d K) := by
  obtain ⟨B,hB⟩ := hb
  have h := scaled_model hd ht (a • e j) hB
  exact ⟨_,_,h.full hd (source_mem E hd hs ht _) (by
    unfold quota
    have hle := scaled_moment hd ht ht' hk hm
    gcongr) (energy_branch hd hs ht j a h) (branch_even hd hs ht hw a)⟩

omit [NeZero d] in
theorem quota_pos (hd : 2 ≤ d) (hk : 0 ≤ K) : 0 < quota d K := by
  have hd' : 0 < d := by omega
  unfold quota
  positivity

omit [NeZero d] in
/-- Use the exact derivative to eliminate any choice of control functions. -/
theorem control_deriv {H G A : ℝ → ℝ} (h : Control H G A K) :
    Control H (deriv H) (deriv (deriv H)) K := by
  have hG : deriv H = G := funext fun z => (h.growth z).deriv
  have hA : deriv G = A := funext fun z => (h.velocity z).deriv
  rw [hG,hA]
  exact h

#print axioms branch_control

end Shift

end
end Landau.Sharp
