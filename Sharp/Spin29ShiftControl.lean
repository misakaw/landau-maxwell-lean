module
public import Sharp.Spin29SegmentControl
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
theorem second_control_transport_shifted
    {c a b : ℝ} {E R D G J S K₁ K₂ K₂dot I M Δ : ℝ → ℝ}
    (hab : a ≤ b)
    (hEcont : ContinuousOn E (Icc a b))
    (hRcont : ContinuousOn R (Icc a b))
    (hKcont : ContinuousOn K₂ (Icc a b))
    (hEderiv : ∀ s ∈ Ioo a b, HasDerivAt E (2*G s) s)
    (hRderiv : ∀ s ∈ Ioo a b, HasDerivAt R (-2*Δ s*S s) s)
    (hKderiv : ∀ s ∈ Ioo a b, HasDerivAt K₂ (K₂dot s) s)
    (hFirst : ∀ s ∈ Ioo a b, ∀ r : ℝ,
      0 ≤ D s - 2*r*R s + r^2*K₁ s)
    (hEnergy : ∀ s ∈ Ioo a b, D s ≤ G s)
    (hAxisEnergy : ∀ s ∈ Ioo a b, M s*J s ≤ G s)
    (hScore : ∀ s ∈ Ioo a b, ∀ r : ℝ,
      2*(-2*r*(s-c)*Δ s)*S s ≤ M s*J s +
        (4*r^2*(s-c)^2*(Δ s)^2/M s)*I s)
    (hKrate : ∀ s ∈ Ioo a b,
      K₁ s + (4*(s-c)^2*(Δ s)^2/M s)*I s ≤ K₂dot s)
    :
    ∀ r : ℝ, E a - 2*r*(a-c)*R a + r^2*K₂ a ≤
      E b - 2*r*(b-c)*R b + r^2*K₂ b := by
  intro r
  let P : ℝ → ℝ := fun s => E s - 2*r*(s-c)*R s + r^2*K₂ s
  have hPcont : ContinuousOn P (Icc a b) := by
    unfold P
    have hc := (hEcont.sub (((continuousOn_id.sub (continuousOn_const (c:=c))).mul hRcont).const_mul (2*r))).add
      (hKcont.const_mul (r^2))
    refine hc.congr ?_
    intro s hs
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq]
    ring
  have hPderiv : ∀ s ∈ Ioo a b,
      HasDerivAt P (2*G s - 2*r*R s + 4*r*(s-c)*Δ s*S s + r^2*K₂dot s) s := by
    intro s hs
    have hclock : HasDerivAt (fun t => t-c) 1 s := by
      simpa using (hasDerivAt_id s).sub_const c
    have hlin := hclock.mul (hRderiv s hs)
    have hh := (hEderiv s hs).sub (hlin.const_mul (2*r)) |>.add
      ((hKderiv s hs).const_mul (r^2))
    convert hh using 1 <;> (try funext x) <;> simp [P] <;> ring
  have hPmono : MonotoneOn P (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hPcont
    · intro s hs
      have hs' : s ∈ Ioo a b := by simpa using hs
      exact (hPderiv s hs').differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Ioo a b := by simpa using hs
      have hscore := hScore s hs' r
      have hfirst := hFirst s hs' r
      have henergy := hEnergy s hs'
      have haxis := hAxisEnergy s hs'
      have hrate := hKrate s hs'
      rw [(hPderiv s hs').deriv]
      have hpay : D s - 2*r*R s -
          (4*r^2*(s-c)^2*(Δ s)^2/M s)*I s ≤
          2*G s - 2*r*R s + 4*r*(s-c)*Δ s*S s := by
        nlinarith [hscore, henergy, haxis]
      have hr2 : 0 ≤ r^2 := sq_nonneg r
      have hrate' := mul_le_mul_of_nonneg_left hrate hr2
      have hrate'' : D s - 2*r*R s + r^2*K₁ s ≤
          D s - 2*r*R s - r^2*(4*(s-c)^2*(Δ s)^2/M s)*I s +
            r^2*K₂dot s := by
        nlinarith [hrate']
      have hderivLower : 0 ≤ D s - 2*r*R s -
          r^2*(4*(s-c)^2*(Δ s)^2/M s)*I s + r^2*K₂dot s :=
        (hfirst).trans hrate''
      have hpay' := add_le_add_right hpay (r^2*K₂dot s)
      have hderivNonneg : 0 ≤
          2*G s - 2*r*R s + 4*r*(s-c)*Δ s*S s + r^2*K₂dot s := by
        ring_nf at hderivLower hpay' ⊢
        linarith
      exact hderivNonneg
  simpa [P] using hPmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

end Turn
end Dual
end
end Landau.Sharp
