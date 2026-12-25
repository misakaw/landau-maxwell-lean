module
public import Sharp.MaxInfo
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem tilt_pass {t n : ℝ} (ht : 0 ≤ t) (hn : 0 ≤ n)
    (I B M L : ℝ → ℝ)
    (hi : AbsolutelyContinuousOnInterval I 0 t)
    (hb : AbsolutelyContinuousOnInterval B 0 t)
    (hz : B 0 = 0)
    (hr : ∀ x ∈ Icc 0 t, 0 ≤ B x ∧ 0 ≤ I x ∧ 0 ≤ M x ∧ 0 ≤ L x)
    (ho : ∀ᵐ x : ℝ, x ∈ Icc 0 t → 0 < x →
      deriv I x / 2 ≤ I x + n*(L x-I x) - M x*(I x)^2)
    (hc : ∀ x ∈ Icc 0 t, 0 < x →
      deriv B x /2 + B x + n*B x*(B x*L x-1) ≤ M x) :
    B t*I t ≤ 1 := by
  let Z : ℝ → ℝ := fun x => B x * I x
  have hZac : AbsolutelyContinuousOnInterval Z 0 t := by
    change AbsolutelyContinuousOnInterval (fun x => B x * I x) 0 t
    exact hb.mul hi
  have hinit : Z 0 ≤ 1 := by simp [Z, hz]
  have hderiv : ∀ᵐ x : ℝ, x ∈ Icc 0 t → 1 < Z x → deriv Z x ≤ 0 := by
    filter_upwards [hb.ae_differentiableAt, hi.ae_differentiableAt, ho,
      volume.ae_ne 0, volume.ae_ne t] with x hBd hId hIode h0 ht' hxI hxZ
    have hxpos : 0 < x := by
      rcases lt_or_eq_of_le hxI.1 with hp | heq
      · exact hp
      · exact False.elim (h0 heq.symm)
    have hnon := hr x hxI
    rcases hnon with ⟨hBnon, hInon, hMnon, hLnon⟩
    have hBderiv : HasDerivAt B (deriv B x) x :=
      (hBd (by simpa [uIcc_of_le ht] using hxI)).hasDerivAt
    have hIderiv : HasDerivAt I (deriv I x) x :=
      (hId (by simpa [uIcc_of_le ht] using hxI)).hasDerivAt
    have hZderiv := hBderiv.mul hIderiv
    have hprod : deriv Z x = deriv B x * I x + B x * deriv I x := by
      have h := hZderiv.deriv
      dsimp [Z] at h ⊢
      exact h
    have hci := hc x hxI hxpos
    have hoi := hIode hxI hxpos
    have hc' := mul_le_mul_of_nonneg_right hci hInon
    have ho' := mul_le_mul_of_nonneg_left hoi hBnon
    have hBbound : deriv B x / 2 * I x ≤
        M x*I x - B x*I x - n*B x*I x*(B x*L x-1) := by
      nlinarith [hc']
    have hIbound : B x * (deriv I x / 2) ≤
        B x*I x + n*B x*(L x-I x) - B x*M x*(I x)^2 := by
      nlinarith [ho']
    have hsum := add_le_add hBbound hIbound
    have hfactor : deriv Z x / 2 ≤
        (1-B x*I x)*(M x*I x+n*B x*L x) := by
      rw [hprod]
      nlinarith [hsum]
    have hsource : 0 ≤ M x*I x+n*B x*L x := by positivity
    have hneg : (1-B x*I x)*(M x*I x+n*B x*L x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hsource
    nlinarith [hfactor, hneg]
  have hbound := ac_barrier_of_deriv (a := 0) (b := t) (Z := Z) ht hZac hinit hderiv
  simpa [Z] using hbound

#print axioms tilt_pass
end
end Landau.Sharp
