module
public import Sharp.TiltMixed28Bounds
public import Sharp.TiltMixed28Joint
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

variable {x y p D l c u v B₁ H : ℝ} {A : Angular}

theorem hot_four_le (g : ℝ) (hu : 0 ≤ u) (hv : u ≤ v) :
    Hfour g u ≤ Hfour g v := by
  unfold Hfour
  linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg g),pow_le_pow_left₀ hu hv 2]

theorem cold_four_le (q : ℝ) (hu : 0 ≤ u) (hv : u ≤ v) :
    Cfour q u ≤ (q^4+q^4/2)+5*v^2 := by
  unfold Cfour
  linarith only [sq_nonneg (q^2-2*u),pow_le_pow_left₀ hu hv 2]

structure PathBounds (p x y B₁ H : ℝ) (A : Angular) : Prop where
  h0 : 0 ≤ A.hot
  h1 : A.hot ≤ A.noiseVar/chordD p x y
  h2 : A.hot ≤ 1/floorH p y
  c0 : 0 ≤ A.cold
  c1 : A.cold ≤ B₁/chordD p x y
  aa : 0 ≤ A.aa
  zz : 0 ≤ A.zz
  sum : 2*A.aa+y*A.zz+A.cov ≤ H

def major (p x y l b c B₁ H : ℝ) (A : Angular) :=
  11/8*A.u^2+A.v^2 + (8/11*(A.noiseVar/chordD p x y)+(B₁/chordD p x y-2*c+
    c^2*A.variance x 1 (2-x*y) y)) - 2*l*c*A.v*b*x*A.q +
    (13/16+4/3*x)*H + (8/13*Hfour A.g (1/floorH p y)+
      3/16*x*((A.q^4+A.q^4/2)+5*(B₁/chordD p x y)^2))

theorem PathBounds.control (h : PathBounds p x y B₁ H A) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hb : b ∈ Icc (0:ℝ) 1) (hd : D ≤ 2-x*y) (l c : ℝ) :
    A.cost x l b c D y ≤ major p x y l b c B₁ H A := by
  have hb' : b^2 ≤ 1 := by simpa using pow_le_pow_left₀ hb.1 hb.2 2
  have ht : A.time b D y ≤ H := by
    apply le_trans _ h.sum
    unfold Angular.time
    linarith only [mul_le_mul_of_nonneg_left (hd.trans (sub_le_self _ (mul_nonneg hx hy))) h.aa,
      mul_le_mul_of_nonneg_left hb' (mul_nonneg h.zz hy)]
  have hv : A.variance x b D y ≤ A.variance x 1 (2-x*y) y := by
    unfold Angular.variance
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg A.g),
      mul_le_mul_of_nonneg_right hb' (show 0 ≤ x^2*y*A.q^2 by positivity)]
  unfold Angular.cost major
  linarith only [h.h1,h.c1,mul_le_mul_of_nonneg_left hv (sq_nonneg c),
    mul_le_mul_of_nonneg_left ht (show 0 ≤ 13/16+4/3*x by positivity),
    hot_four_le A.g h.h0 h.h2,mul_le_mul_of_nonneg_left (cold_four_le A.q h.c0 h.c1) hx]

#print axioms PathBounds.control

end TiltMixed

end
end Landau.Sharp
