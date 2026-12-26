module
public import Sharp.CovCost
public import Sharp.CubicComparison

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem cubic_cost {d : ℕ} {ν : Curve d} {t C A B D : ℝ}
    (hv : MomentFlow ν) (ht : 0 < t)
    (hc : ∀ x, 0 < x → x ≤ t → ∀ n,
      Regular (flowLog ν (regR n) (regS n) x) →
      sliceCost ν n x ≤ C+2*A*scale x+3*B*scale x^2+4*D*scale x^3+
        (C+A*scale x+B*scale x^2+D*scale x^3)^2/(d:ℝ))
    (hn : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      0 ≤ C+A*s+B*s^2+D*s^3) :
    ScaledD ν t ≤ (d:ℝ)+C+A*scale t+B*scale t^2+D*scale t^3 := by
  have hd := hv.dim
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let C₀ := (d:ℝ)+C
  let Cₜ := (d:ℝ)+C+A*scale t+B*scale t^2+D*scale t^3
  have hseq : ∀ n : ℕ,
      scaledGap Cₜ (along (flowCoeff ν (regR n) (regS n))
        (flowLog ν (regR n) (regS n))) t ≤ 0 := by
    intro n
    let M := flowCoeff ν (regR n) (regS n)
    let U := flowLog ν (regR n) (regS n)
    have hf := hv.smoothed (b := t) (rescaling_reg n) (le_refl 0)
    have hrate := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr
      (hf.rate_integrable ht.le)
    have hbal : ∀ x ∈ Icc (0:ℝ) t,
        along M U x-along M U 0 = ∫ r in (0:ℝ)..x, rate M U r := by
      intro x hx
      exact hf.balance hx
    have hstat : ∀ᵐ x : ℝ, x ∈ Icc 0 t → 0 < x →
        C₀+A*scale x+B*scale x^2+D*scale x^3 <
          (Real.exp (2*x)-1)*along M U x →
        2*(Real.exp (2*x)-1)*along M U x + (Real.exp (2*x)-1)^2 *
          (along M U x+rate M U x/2) ≤
          C₀+2*A*scale x+3*B*scale x^2+4*D*scale x^3 := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (hf.regular_ae ht.le)] with x hx
      intro hxI hxpos htrig
      have hreg := hx hxI
      let p := C+A*scale x+B*scale x^2+D*scale x^3
      have hsrange := scale_range hxpos
      have hsp : 0 ≤ scale x ∧ scale x ≤ 1 := ⟨hsrange.1.le, hsrange.2.le⟩
      have hp0 : 0 ≤ p := by dsimp [p]; exact hn _ hsp.1 hsp.2
      have hval : d+C+A*scale x+B*scale x^2+D*scale x^3 <
          sliceValue ν n x := by
        simpa [sliceValue, M, U, C₀] using htrig
      have hres : p ≤ sliceValue ν n x-(d:ℝ) := by
        dsimp [p]
        linarith [hval]
      have hres0 : 0 ≤ sliceValue ν n x-(d:ℝ) := hp0.trans hres
      have hsq : p^2 ≤ (sliceValue ν n x-(d:ℝ))^2 :=
        (sq_le_sq₀ hp0 hres0).2 hres
      have hsq' : p^2/(d:ℝ) ≤
          (sliceValue ν n x-(d:ℝ))^2/(d:ℝ) :=
        div_le_div_of_nonneg_right hsq hp.le
      have hcost := hc x hxpos hxI.2 n hreg
      unfold sliceCost sliceValue at hcost
      dsimp [M, U, p] at hcost hsq' ⊢
      dsimp [C₀] at ⊢
      calc
        _ = (2*(Real.exp (2*x)-1)*along M U x +
            (Real.exp (2*x)-1)^2*(along M U x+rate M U x/2) +
            ((Real.exp (2*x)-1)*along M U x-(d:ℝ))^2/(d:ℝ)-(d:ℝ)) +
            (d:ℝ)-((Real.exp (2*x)-1)*along M U x-(d:ℝ))^2/(d:ℝ) := by ring
        _ ≤ (C+2*A*scale x+3*B*scale x^2+4*D*scale x^3+
            (C+A*scale x+B*scale x^2+D*scale x^3)^2/(d:ℝ)) +
            (d:ℝ)-((Real.exp (2*x)-1)*along M U x-(d:ℝ))^2/(d:ℝ) := by linarith
        _ = (d:ℝ)+C+2*A*scale x+3*B*scale x^2+4*D*scale x^3 +
            ((C+A*scale x+B*scale x^2+D*scale x^3)^2/(d:ℝ)-
              ((Real.exp (2*x)-1)*along M U x-(d:ℝ))^2/(d:ℝ)) := by ring
        _ ≤ (d:ℝ)+C+2*A*scale x+3*B*scale x^2+4*D*scale x^3 := by
          exact add_le_of_nonpos_right (sub_nonpos.mpr hsq')
    have hcomp := cubic_compare ht (along M U) (rate M U) hrate hbal hstat
    have hscale := (scale_range ht).1
    have hraw : scale t * ((Real.exp (2*t)-1)*along M U t-Cₜ) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos hscale.le
      have := hcomp
      dsimp [C₀, Cₜ] at this ⊢
      linarith
    simpa [scaledGap] using hraw
  have hscaled : scale t*(ScaledD ν t-Cₜ) ≤ 0 :=
    le_of_tendsto (scaled_limit hv ht Cₜ) (Eventually.of_forall hseq)
  have hD : ScaledD ν t ≤ Cₜ := by
    by_contra hnot
    have hpos : 0 < scale t*(ScaledD ν t-Cₜ) :=
      mul_pos (scale_range ht).1 (sub_pos.mpr (lt_of_not_ge hnot))
    exact (not_lt_of_ge hscaled) hpos
  simpa [Cₜ] using hD

end
end Landau.Sharp
