module
public import Sharp.SplitHeat29ArcCut
public import Sharp.SplitHeat29ArcPrice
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

namespace Arc
open Turn Two Landau.Velocity.Walk BeamModel Rectangle
variable {t s j c g a h z u k L : ℝ}
open Chord
open Landau.Sharp.Digits.Vector
variable {δ : ℝ}

theorem lifted (hd : 4 ≤ d) (ht : 0 < t)
    (hm : ∀ z ∈ Icc (0:ℝ) 1, 0 ≤ Tight.value (scale t) (beta d) z (1-δ) k h) :
    let s := scale t
    let j := beta d
    let u := 1-s
    let D := driftWidth d t
    let M := angularWidth d t
    0 ≤ gap (1+j) j s u (decay j t) (thermalFactor d t) k h (s-(1-δ)*D)
      (s+j*D) (s+(j-(1-δ))*D+(1-δ)*M) := by
  have hd' : 2 ≤ d := by omega
  have hj := small hd
  obtain ⟨z,hz,h1,h2⟩ := choose ht hj
  have he : angularWidth d t =
      (1-scale t)^2*decay (beta d) t*(loc (scale t) z/box (scale t)) := by
    rw [angular hd',h1]
    have := hj.1
    field_simp
  have hw : driftWidth d t = ((1-scale t)-thermalFactor d t)/(1+2*beta d) := by
    rw [driftWidth_eq,scale,sub_sub_cancel,beta]
    ring
  dsimp only
  rw [he,hw,equilibrium hd',h2]
  exact numeric (sub_pos.mp (remaining t)) hj.1 (hm z hz)

def major (d : ℕ) (δ t k : ℝ) : ℝ :=
  let j := 1/order d
  let R := thermalFactor d t
  (1+j)*Real.exp (-4*j*t)*(scale t)^2*
    (((3+j*R/2)*(1+j)*offer d δ t-5/2*((1+j)+j*k*Real.exp (-2*t))/scale t)/(1+j*R))

theorem bound (hd : 4 ≤ d) (ht : 0 < t) (hδ : δ ∈ Icc (0:ℝ) 1)
    (hm : ∀ z ∈ Icc (0:ℝ) 1, 0 ≤ Tight.value (scale t) (beta d) z (1-δ) k h) :
    major d δ t k ≤ k+k^2/(d:ℝ)+h := by
  have hd' : 2 ≤ d := by omega
  have hj := (small hd).1
  have hR := thermalFactor_pos d t
  obtain ⟨hl,hr⟩ := denom hd' ht hδ
  have hh := gap_rate (by positivity) (by positivity) (positive ht) hl hr (lifted hd ht hm)
  have hs : decay (beta d) t ^ 2 = Real.exp (-4*(1/order d)*t) := by
    rw [sq,decay,← Real.exp_add,beta]
    congr 1
    ring
  have he : beta d*k^2/(1+beta d) = k^2/(d:ℝ) := by
    have hq := order_pos hd'
    have hu : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    unfold beta
    field_simp
    unfold order
    ring
  rw [he,rate,hs,show 1-scale t = Real.exp (-2*t) by rw [scale,sub_sub_cancel] ] at hh
  exact hh

#print axioms bound

end Arc

end SplitHeat
end Dual
end
end Landau.Sharp
