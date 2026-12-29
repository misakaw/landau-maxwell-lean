module
public import Sharp.Aniso29HeatChange
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {d : ℕ} {S : Set ℝ} {t : ℝ}

namespace Delta

/-- Transfer the scalar heat trace plus one distinguished diagonal Hessian
through a polynomial kinetic jet.  This is the separated coefficient form;
the trace contribution is `b Δ`, and the correction is `(a-b) H_kk`. -/
theorem moving_axis_heat_change (hd : 2 ≤ d) (M q : Space d) (k : Fin d)
    {F : ℝ → Space d → ℝ} {a b : ℝ → ℝ} {adot bdot : ℝ}
    (ha : HasDerivWithinAt a adot S t)
    (hb : HasDerivWithinAt b bdot S t)
    (hj : Jet S t F
      (fun x => -Velocity.backward M (F t) x + quad q x)) :
    Change M S t
      (fun s x => b s * lap (F s) x + (a s-b s)*hess k k (F s) x)
      (fun x => (adot+2*b t)*hess k k (F t) x +
        (bdot+2*b t+2*beta d*(b t-a t)) *
          (∑ j ∈ Finset.univ.erase k, hess j j (F t) x) +
        b t * (∑ i, q i) + (a t-b t)*q k +
        4*beta d*(b t-a t)*rotDiv k (F t) x) := by
  let Hpath : ℝ → Space d → ℝ := fun s x => hess k k (F s) x
  have hLap := transport hd hj
  have hAxis := anisotropic_axis_change hd M q k hj
  have hc : HasDerivWithinAt (fun s => a s-b s) (adot-bdot) S t := ha.sub hb
  have hLapS := hLap.scale hb
  have hAxisS := hAxis.scale hc
  have hNeg := hAxisS.scale (hasDerivWithinAt_const t S (-1))
  have hs := hLapS.sub hNeg
  obtain ⟨p,hp0,hEq⟩ := hs
  have hp : Jet S t
      (fun s x => b s * lap (F s) x + (a s-b s)*Hpath s x) p := by
    simpa [Hpath, sub_neg_eq_add, neg_one_mul] using hp0
  refine ⟨p,hp,fun x => ?_⟩
  have hlap : lap (F t) x = hess k k (F t) x +
      ∑ j ∈ Finset.univ.erase k, hess j j (F t) x := by
    unfold lap hess
    rw [← Finset.sum_erase_add Finset.univ (fun j => D j (D j (F t)) x)
      (Finset.mem_univ k)]
    ring
  have halgebra : bdot*lap (F t) x + b t*(2*lap (F t) x + ∑ i, q i) +
      (adot-bdot)*Hpath t x + (a t-b t)*
        (q k - 2*beta d*(∑ j ∈ Finset.univ.erase k, hess j j (F t) x) -
          4*beta d*rotDiv k (F t) x) =
      (adot+2*b t)*hess k k (F t) x +
        (bdot+2*b t+2*beta d*(b t-a t)) *
          (∑ j ∈ Finset.univ.erase k, hess j j (F t) x) +
        b t * (∑ i, q i) + (a t-b t)*q k +
        4*beta d*(b t-a t)*rotDiv k (F t) x := by
    rw [hlap]
    dsimp [Hpath]
    unfold beta order
    ring
  have hEq' : p x + Velocity.backward M
      ((fun s x => b s * lap (F s) x + (a s-b s)*Hpath s x) t) x =
      bdot*lap (F t) x + b t*(2*lap (F t) x + ∑ i, q i) +
        (adot-bdot)*Hpath t x + (a t-b t)*
          (q k - 2*beta d*(∑ j ∈ Finset.univ.erase k, hess j j (F t) x) -
            4*beta d*rotDiv k (F t) x) := by
    have hpathEq : (fun y => b t * lap (F t) y + (a t-b t)*Hpath t y) =
        (fun y => b t * lap (F t) y - -1*((a t-b t)*hess k k (F t) y)) := by
      funext y
      simp [Hpath]
    have hback := congrArg (fun g => Velocity.backward M g x) hpathEq
    calc
      _ = p x + Velocity.backward M
          ((fun s y => b s * lap (F s) y - -1*((a s-b s)*hess k k (F s) y)) t) x := by
            exact congrArg (fun z => p x + z) hback
      _ = bdot*lap (F t) x + b t*(2*lap (F t) x + ∑ i, q i) -
          (0 * ((a t-b t)*hess k k (F t) x) +
            -1*((adot-bdot)*hess k k (F t) x + (a t-b t)*
              (q k - 2*beta d*(∑ j ∈ Finset.univ.erase k,
                hess j j (F t) x) - 4*beta d*rotDiv k (F t) x))) := hEq x
      _ = bdot*lap (F t) x + b t*(2*lap (F t) x + ∑ i, q i) +
          (adot-bdot)*Hpath t x + (a t-b t)*
            (q k - 2*beta d*(∑ j ∈ Finset.univ.erase k, hess j j (F t) x) -
              4*beta d*rotDiv k (F t) x) := by
                simp [Hpath]
                ring
  change p x + Velocity.backward M
    ((fun s x => b s * lap (F s) x + (a s-b s)*Hpath s x) t) x = _
  rw [hEq']
  exact halgebra

end Delta
end Dual
end
end Landau.Sharp
