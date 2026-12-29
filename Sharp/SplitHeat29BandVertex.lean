module
public import Sharp.SplitHeat29BandPhysical
public import Sharp.SplitHeat29BandMix
public import Sharp.SplitHeat29TangentSum
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Band
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreBand
open Landau.Sharp.Dual.SplitHeat.Tangent

theorem vertex (k : Fin d) {x : Fin d → ℝ} {D : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i ∈ Finset.univ.erase k, x i = D)
    {f : ℝ → ℝ} (hc : ∀ t ∈ Icc (0:ℝ) 1,
      f (t*D) ≤ mix t (f 0) (f D)) :
    (∑ i ∈ Finset.univ.erase k, f (x i)) ≤ (order d-1)*f 0+f D := by
  have hd : 0 ≤ D := hs ▸ Finset.sum_nonneg (fun i _ => hx i)
  have hb (i : Fin d) (hi : i ∈ Finset.univ.erase k) : x i ≤ D :=
    (Finset.single_le_sum (f:=x) (fun i _ => hx i) hi).trans_eq hs
  rcases hd.eq_or_lt with h|h
  · have he : (∑ i ∈ Finset.univ.erase k, f (x i)) =
        (∑ _i ∈ Finset.univ.erase k, f 0) := by
      refine Finset.sum_congr rfl (fun i hi => congrArg f ?_)
      exact le_antisymm ((hb i hi).trans h.ge) (hx i)
    rw [he,side_const,← h]
    exact le_of_eq (by ring)
  refine le_trans (b:=∑ i ∈ Finset.univ.erase k, (f 0+x i/D*(f D-f 0))) ?_ ?_
  · refine Finset.sum_le_sum fun i hi => ?_
    have hh := hc (x i/D) ⟨div_nonneg (hx i) h.le,(div_le_one h).mpr (hb i hi)⟩
    rw [div_mul_cancel₀ _ h.ne'] at hh
    unfold mix at hh
    linarith only [hh]
  rw [Finset.sum_add_distrib,side_const,← Finset.sum_mul,← Finset.sum_div,hs,
    div_self h.ne']
  exact le_of_eq (by ring)

namespace Tray
variable (p : Tray)

def localHeat (g a z : ℝ) := (p.lead+p.slope*((p.j-z)*p.R g)+p.j*p.η a)^2/
  (1+(p.j-z)*p.R g)

namespace Good
variable {p : Tray} {g a : ℝ} (hp : p.Good)
include hp

theorem chord (hg : g ∈ Icc (1/10:ℝ) (1/4)) (a : ℝ)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    p.localHeat g a (t*p.D) ≤ mix t (p.localHeat g a 0) (p.localHeat g a p.D) := by
  obtain ⟨_,hM,hN⟩ := hp.denom hg
  have h := mix_sq ht hM hN (p.lead+p.slope*(p.j*p.R g)+p.j*p.η a)
    (p.lead+p.slope*((p.j-p.D)*p.R g)+p.j*p.η a)
  unfold localHeat
  rw [sub_zero]
  have hm : mix t (p.M g) (p.N g) = 1+(p.j-t*p.D)*p.R g := by
    unfold mix M N
    ring
  have hv : mix t (p.lead+p.slope*(p.j*p.R g)+p.j*p.η a)
      (p.lead+p.slope*((p.j-p.D)*p.R g)+p.j*p.η a) =
      p.lead+p.slope*((p.j-t*p.D)*p.R g)+p.j*p.η a := by unfold mix; ring
  rw [hm,hv] at h
  exact h

theorem remainder (hg : g ∈ Icc (1/10:ℝ) (1/4)) (a : ℝ) :
    (p.q-1)*p.localHeat g a 0 + p.localHeat g a p.D =
      p.q*p.lead^2+p.meanCost g a+p.rest g a := by
  obtain ⟨_,hM,hN⟩ := hp.denom hg
  have := hp.hj.1
  unfold localHeat q meanCost rest gap m
  rw [sub_zero,show 1+p.j*p.R g = p.M g from rfl,
    show 1+(p.j-p.D)*p.R g = p.N g from rfl]
  field_simp
  unfold M N
  ring

end Good
end Tray

#print axioms vertex
#print axioms Tray.Good.remainder

end Band

end SplitHeat
end Dual
end
end Landau.Sharp
