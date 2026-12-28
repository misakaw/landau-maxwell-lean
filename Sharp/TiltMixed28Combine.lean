module
public import Sharp.TiltMixed28Path
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace TiltMixed

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}


open PlaneBox PlaneHeat

inductive Test
  | unit | u2 | v2 | g2 | g4 | q2 | q4 | vq | hot | cold | hot2 | time

def values (A : Angular) (U H : ℝ) : Test → ℝ
  | .unit => 1
  | .u2 => A.u^2
  | .v2 => A.v^2
  | .g2 => A.g^2
  | .g4 => A.g^4
  | .q2 => A.q^2
  | .q4 => A.q^4
  | .vq => A.v*A.q
  | .hot => U
  | .cold => A.noiseVar
  | .hot2 => U^2
  | .time => H

def listMean {n : ℕ} (w : Fin n → ℝ) (B : Fin n → Angular)
    (U H : Fin n → ℝ) (k : Test) : ℝ :=
  ∑ i, w i*values (B i) (U i) (H i) k

def combine (p x y l b c : ℝ) (m : Test → ℝ) : ℝ :=
  11/8*m .u2+m .v2 +
    (8/11*(m .cold/chordD p x y)+(m .hot/chordD p x y-2*c*m .unit+
      c^2*(m .cold+(2-x*y)*m .g2+x^2*y*m .q2))) - 2*l*c*b*x*m .vq +
    (13/16+4/3*x)*m .time +
    (8/13*(1/4*m .g4+m .g2/floorH p y+3*m .unit/(floorH p y)^2) +
      3/16*x*((m .q4+m .q4/2)+5*(m .hot2/(chordD p x y)^2)))

variable {p x y D b c l : ℝ} {n : ℕ} {w U H : Fin n → ℝ} {B : Fin n → Angular}

theorem combine_sum (p x y l b c : ℝ) (w U H : Fin n → ℝ) (B : Fin n → Angular) :
    combine p x y l b c (listMean w B U H) =
      ∑ i, w i*major p x y l b c (U i) (H i) (B i) := by
  simp only [combine,listMean,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [values,major,Angular.variance,Hfour]
  ring

theorem control_total (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, PathBounds p x y (U i) (H i) (B i)) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hb : b ∈ Icc (0:ℝ) 1) (hd : D ≤ 2-x*y) (l c : ℝ) :
    pathCost w B x l b c D y ≤ combine p x y l b c (listMean w B U H) := by
  rw [combine_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ((h i).control hx hy hb hd l c) (hw i)

#print axioms control_total

end TiltMixed

end
end Landau.Sharp
