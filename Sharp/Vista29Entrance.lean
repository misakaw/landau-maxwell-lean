module
public import Sharp.Vista29Data
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Vista
variable {d : ℕ}

open Dual.SplitHeat.Rectangle Dual.SplitHeat.BeamModel Landau.Dynamics Landau.Velocity.Walk
variable {t j a b δ : ℝ}
open Dual.SplitHeat
variable {w P B y v f : ℝ}
open Landau.Velocity.Atom Landau.Angular Landau.Paper Landau.Paper.TwoBeamAudit
variable {k : Fin d} {z : Space d} {ι : Type*} [Fintype ι] {C : Cloud ι d}

/-- Scalar outputs required from a single conditional comparison at
the initial endpoint. The unrotated contribution can have either sign
below zero, so only an upper estimate by the discrepancy is needed. -/
def Entrance (δ t : ℝ) (k : Fin d) (z : Space d) (a : ℝ) : Prop :=
  let j := beta d
  let L := spreadAt δ t k z
  let r := r2 (coldAt δ t k z)
  ∃ A B W D q : ℝ,
    B ≤ r*(1-(rho j t)^2) ∧
    A ≤ L*r*(1-(rho j t)^2)+(rho j t)^2*r^2*deviation j t ∧
    A ≤ L^2/(2*j) ∧
    W ≤ (j/L)^2*(A/9+4*L/45*B) ∧
    D^2 ≤ 10/3*W ∧
    q^2 ≤ travelTime t*loadAt k t z/L*D^2 ∧ a ≤ price d δ t*q

theorem Strip.single (h : Strip d t δ w) (he : Entrance δ t k z a) :
    a ≤ lead (beta d) (travelTime t) (scale t)*(loadAt k t z/(1+beta d)) := by
  obtain ⟨A,B,W,D,q,hB,hg,hh,hW,hD,hq,ha⟩ := he
  have hl := spread_one h.dim δ t k z
  have hr : 0 ≤ r2 (coldAt δ t k z) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv := bridge (small h.dim) h.time hr hl (h.cold_bound k z) hB hg hh hW
  refine ha.trans (projected (small h.dim) ⟨(positive h.time).le,h.short⟩
    (price_bound h.dim h.time (Ioc_subset_Icc_self h.range)).2
    (load_nonneg h.dim h.time k z) h.vpos.le hl hv hD ?_)
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hq (sq_nonneg _)

theorem Strip.entrance {a : ι → ℝ} (h : Strip d t (diffusivity C.start k) w)
    (hs : Standard C.start)
    (he : ∀ i, Entrance (diffusivity C.start k) t k (C.z i) (a i)) :
    ∑ i, C.p i*a i ≤ lead (beta d) (travelTime t) (scale t)*w := by
  have hj := (small h.dim).1
  have hu : 0 < 1+beta d := by positivity
  refine (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h.single (he i)) (C.positive i).le).trans (le_of_eq ?_)
  calc
    _ = lead (beta d) (travelTime t) (scale t) *
        ((∑ i, C.p i * loadAt k t (C.z i))/(1+beta d)) := by
      rw [Finset.sum_div,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h.load_sum hs,mul_div_cancel_left₀ _ hu.ne']

#print axioms Strip.entrance

end Vista
end
end Landau.Sharp
