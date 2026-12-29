module
public import Sharp.Spin29WeakControl
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Turn

/-- Variable covariance and anisotropy coefficients in the second angular
transport. The score budget and the rate for `K₂` are paired pointwise in time. -/
theorem second_control_transport_variable
    {T : ℝ} {E R D G J S K₁ K₂ K₂dot I M Δ : ℝ → ℝ}
    (hT : 0 ≤ T)
    (hEcont : ContinuousOn E (Icc 0 T))
    (hRcont : ContinuousOn R (Icc 0 T))
    (hKcont : ContinuousOn K₂ (Icc 0 T))
    (hEderiv : ∀ s ∈ Ioo 0 T, HasDerivAt E (2*G s) s)
    (hRderiv : ∀ s ∈ Ioo 0 T, HasDerivAt R (-2*Δ s*S s) s)
    (hKderiv : ∀ s ∈ Ioo 0 T, HasDerivAt K₂ (K₂dot s) s)
    (hFirst : ∀ s ∈ Ioo 0 T, ∀ r : ℝ,
      0 ≤ D s - 2*r*R s + r^2*K₁ s)
    (hEnergy : ∀ s ∈ Ioo 0 T, D s ≤ G s)
    (hAxisEnergy : ∀ s ∈ Ioo 0 T, M s*J s ≤ G s)
    (hScore : ∀ s ∈ Ioo 0 T, ∀ r : ℝ,
      2*(-2*r*s*Δ s)*S s ≤ M s*J s +
        (4*r^2*s^2*(Δ s)^2/M s)*I s)
    (hKrate : ∀ s ∈ Ioo 0 T,
      K₁ s + (4*s^2*(Δ s)^2/M s)*I s ≤ K₂dot s)
    (hKzero : K₂ 0 = 0) (hEzero : 0 ≤ E 0) :
    ∀ r : ℝ, 0 ≤ E T - 2*r*T*R T + r^2*K₂ T := by
  intro r
  let P : ℝ → ℝ := fun s => E s - 2*r*s*R s + r^2*K₂ s
  have hPcont : ContinuousOn P (Icc 0 T) := by
    apply (hEcont.sub ((continuousOn_id.mul hRcont).const_mul (2*r))).add
      (hKcont.const_mul (r^2)) |>.congr
    intro s hs
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq]
    ring
  have hPderiv : ∀ s ∈ Ioo 0 T,
      HasDerivAt P (2*G s - 2*r*R s + 4*r*s*Δ s*S s + r^2*K₂dot s) s := by
    intro s hs
    have hlin := (hasDerivAt_id s).mul (hRderiv s hs)
    have hh := (hEderiv s hs).sub (hlin.const_mul (2*r)) |>.add
      ((hKderiv s hs).const_mul (r^2))
    convert hh using 1 <;> (try funext x) <;> simp [P, id_eq] <;> ring
  have hPmono : MonotoneOn P (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hPcont
    · intro s hs
      have hs' : s ∈ Ioo 0 T := by simpa using hs
      exact (hPderiv s hs').differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Ioo 0 T := by simpa using hs
      have hscore := hScore s hs' r
      have hfirst := hFirst s hs' r
      have henergy := hEnergy s hs'
      have haxis := hAxisEnergy s hs'
      have hrate := hKrate s hs'
      rw [(hPderiv s hs').deriv]
      have hpay : D s - 2*r*R s -
          (4*r^2*s^2*(Δ s)^2/M s)*I s ≤
          2*G s - 2*r*R s + 4*r*s*Δ s*S s := by
        nlinarith [hscore, henergy, haxis]
      have hr2 : 0 ≤ r^2 := sq_nonneg r
      have hrate' := mul_le_mul_of_nonneg_left hrate hr2
      have hrate'' : D s - 2*r*R s + r^2*K₁ s ≤
          D s - 2*r*R s - r^2*(4*s^2*(Δ s)^2/M s)*I s +
            r^2*K₂dot s := by
        nlinarith [hrate']
      have hderivLower : 0 ≤ D s - 2*r*R s -
          r^2*(4*s^2*(Δ s)^2/M s)*I s + r^2*K₂dot s :=
        (hfirst).trans hrate''
      have hpay' := add_le_add_right hpay (r^2*K₂dot s)
      have hderivNonneg : 0 ≤
          2*G s - 2*r*R s + 4*r*s*Δ s*S s + r^2*K₂dot s := by
        ring_nf at hderivLower hpay' ⊢
        linarith
      exact hderivNonneg
  have hzero : P 0 = E 0 := by simp [P, hKzero]
  have hle : P 0 ≤ P T := hPmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  rw [hzero] at hle
  simpa [P] using hEzero.trans hle

end Turn
end Dual
end
end Landau.Sharp
