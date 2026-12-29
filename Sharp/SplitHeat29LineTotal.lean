module
public import Sharp.SplitHeat29LineTerms
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace BeamModel
open Turn Two Landau.Velocity.Walk
variable {i j k : Fin d} {T : ℝ} {G : Profile} {p : Space d}

theorem due_eq (hd : 2 ≤ d) (hs : Standard μ) (hk : AxialData μ k) (ht : 0 < t)
    {S : Scheme d} (hL : S.L = star k) (hM : S.M = prescribed μ)
    (hN : S.N t = Velocity.driftRate (prescribed μ t) (order d)) {r l : ℝ}
    (hp : S.p t = axis k r l) (hg : G.κ = 0) (p : Space d) (T : ℝ) :
    G.due S μ k p T t (chordInfo μ 0 ((d:ℝ)/order d) t) =
      gross d t (S.u t) (S.c t) r l (G.axial t) (G.H t) (G.speed t) (G.D t) := by
  have hf : S.q t =
      axis k (S.c t*(l-2*r)) (S.c t*((1/order d)*r-(1+1/order d)*l)) := by
    rw [Scheme.q,hL,hp,source_pair hd]
  have hn := axis_heat G (hN.trans (hk.driftRate hd hs t)) hp
  have hv : changeRate (S.M t) (clockTemp μ t) =
      axis k (H d t-2*Line.base d t) (g d t) := by
    rw [hM,hk.growth hd hs,H,sub_right_comm,sub_self,zero_sub]
    rfl
  have hz : clockTemp μ t = axis k (Line.cap d t+Line.base d t) (E d t) := by
    rw [hk.temps hs]
    unfold Line.cap Axial.cap Line.base massB
    rw [sub_add_cancel]
    rfl
  have hm : S.M t = axis k (E d t) (M d t) := hM ▸ hk.matrix_eq hd hs t
  have hc := cap_pos hd hs hk ht
  rw [Profile.due,Profile.billAt,Profile.turnAt,hg,mul_zero,zero_mul,add_zero,
    no_extra hs hk,add_zero,charge_pair hf,bill]
  change cost _ _ _ _ _ _ _ + 2*S.u t*driftBill _ (S.q t) _ + _ = _
  rw [hf,linear_pair k hv,hm,hL,hp,hn,hz,price_pair,fee_pair hd hs hk]
  exact axis_scalar _ (order_pos hd) (Line.gap_pos hd ht) (M_pos hd t)
    (top_eq hc _ _) (low_eq ht d hd _ _) (U_eq hd ht _ _ _ _) (V_eq hd _ _ _ _ _ _ _ _)

#print axioms due_eq

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
