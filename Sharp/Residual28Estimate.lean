module
public import Sharp.Residual28Paid
public import Sharp.Drift28Cap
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

open Landau.Velocity.Walk

namespace Delta

def addFee (p P : Space d) (a : ℝ) (i : Fin d) := P i + a/((d:ℝ)*p i)

theorem fee_sum (hd : 2 ≤ d) (p : Space d) (hp : ∀ i, 0 < p i) (a : ℝ) :
    ∑ i, p i * (a/((d:ℝ)*p i)) = a := by
  have h : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have he (i : Fin d) : p i * (a/((d:ℝ)*p i)) = a/(d:ℝ) := by
    have hi := hp i
    field_simp
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ h.ne']

theorem fee_allowance (hd : 2 ≤ d) (μ : Measure (Space d)) (k : Fin d)
    (t x h κ : ℝ) (p P : Space d) (hp : ∀ i, 0 < p i) (a : ℝ) :
    allowance μ k t x h κ p (addFee p P a) = allowance μ k t x h κ p P + a := by
  conv_rhs => rhs;rw [← fee_sum hd p hp a]
  unfold allowance addFee
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem fee_price (hd : 2 ≤ d) (μ : Measure (Space d)) (k : Fin d)
    (t x h κ : ℝ) (p P U I : Space d) (hp : ∀ i, 0 < p i) (a : ℝ) :
    price μ k t x h κ p (addFee p P a) U I = price μ k t x h κ p P U I + a := by
  conv_rhs => rhs;rw [← fee_sum hd p hp a]
  unfold price addFee
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

variable [NeZero d] {R : Clock} {G : Gauge} {k : Fin d} {p U : Space d}
    {P Q : ℝ → Space d} {L δ : ℝ} {ι : Type*} [Fintype ι] {B : Cloud ι d}

/-- It suffices to compare the averaged residual. In particular two
transverse errors may have opposite signs. -/
theorem Comparison.estimate (hc : Comparison R G B.start k p t P Q L)
    (hR : R.Valid t) (hG : G.Valid (R.scheme B.start k p t) t)
    (hv : MomentFlow ν) (he : ν 0 = B.start) (ht : 0 < t)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    (hm : MinDiffusion B.start δ) (hp : ∀ i, 0 < p i) (hl : Turn.Level k p)
    (hb : t ≤ 1/2 ∨ G.κ = 0)
    (hs : 2*G.κ * deriv (Shift.cloudEnergy B k t) 1 ≤
      ∑ i, U i * tagInfo B (tagLogKernel B 0 t) i)
    (hw : ∀ i, 0 ≤ 1/p i - 2*G.H t + U i) :
    2*R.u t * dissipationAt ν t ≤ Delta.price B.start k t (R.u t) (G.H t) G.κ p (P t) U
      (chordInfo B.start δ ((d:ℝ)/order d) t) + L*t := by
  have hn : Standard B.start := he ▸ hv.normal 0 le_rfl
  rw [← fee_price hv.dim _ _ _ _ _ _ _ _ _ _ hp]
  refine Delta.estimate hR hv he ht hk hm hp hl hG (hc.zero hv.dim ht.le hp hR hG)
    (hc.continuous hv.dim hn hR hG) (fun _ h => hc.rate hv.dim hn hR hG h) ?_ hb hs hw
  rw [fee_allowance hv.dim _ _ _ _ _ _ _ _ hp,billAt,evolve_top]

#print axioms Comparison.estimate

end Delta

end Dual

end
end Landau.Sharp
