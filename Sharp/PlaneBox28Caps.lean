module
public import Sharp.PlaneBox28Bern
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneBox

open PlaneMix PlaneAxis

variable {x y z p q w : ℝ}

theorem scale_chi (t : ℝ) : chi t * (2-chi t) = scale t := by
  rw [chi,scale,show -2*t = -t + -t by ring,Real.exp_add]
  ring

def coeffP : List (List ℕ) := [
  [12500000000, 85937500000,
    242968750000, 366859375000,
    320243750000, 162845937500,
    45687031250, 5756871875],
  [52812500000, 371218750000,
    1063781250000, 1616862500000,
    1412233750000, 714935812500,
    199383531250, 25194887500],
  [86250000000, 625403125000,
    1825062500000, 2798282500000,
    2446041750000, 1231078900000,
    340621700000, 43213630000],
  [66875000000, 508271875000,
    1522187500000, 2362267625000,
    2067163450000, 1032083545000,
    282435060000, 36040611000],
  [23750000000, 195521875000,
    609468750000, 962840875000,
    843917900000, 416443941000,
    112103978000, 14435524600],
  [2812500000, 27371875000,
    91531250000, 148852625000,
    130806200000, 63349421000,
    16594118000, 2170528024] ]

theorem capP_id (x y : ℝ) :
    7812500000 * (capP (x*(2-x)) - hotCap (remTime x y)) =
      x^3 * grid (5*x) (10*y-5) coeffP := by
  norm_num [capP,hotCap,remTime,grid,series,coeffP]
  ring

theorem capP_bound (ht : 0 < t) (hu : chi t ≤ 1/5) :
    hotCap t ≤ capP (scale t) := by
  obtain ⟨hl,hr⟩ := rem_bounds ht hu
  have hx := chi_pos ht
  have hg := grid_nonneg (x:=5*chi t) (y:=10*remainder t-5)
    (by positivity) (by linarith) (by linarith) (by linarith) coeffP
  have hh := mul_nonneg (pow_nonneg hx.le 3) hg
  rw [← capP_id,rem_reconstruct ht,scale_chi] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by norm_num))

#print axioms capP_bound

def coeffQ : List (List ℕ) := [
  [312500000, 1875000000,
    4529687500, 5606250000,
    3720843750, 1261581250,
    199748125, 19948125],
  [1078125000, 6546875000,
    15890000000, 19577125000,
    12744106250, 4117073750,
    594964750, 66122250],
  [1359375000, 8390625000,
    20494375000, 25103487500,
    15921722500, 4792718500,
    590939300, 79580800],
  [734375000, 4640625000,
    11437500000, 13900600000,
    8494482000, 2280500400,
    195955640, 40587240],
  [140625000, 921875000,
    2303437500, 2767987500,
    1596022000, 343274400,
    233052, 7180652] ]

theorem capQ_id (x y : ℝ) :
    156250000 * (capQ (x*(2-x)) - coldCap (remTime x y)) =
      x^2 * grid (5*x) (10*y-5) coeffQ := by
  norm_num [capQ,coldCap,remTime,grid,series,coeffQ]
  ring

theorem capQ_bound (ht : 0 < t) (hu : chi t ≤ 1/5) :
    coldCap t ≤ capQ (scale t) := by
  obtain ⟨hl,hr⟩ := rem_bounds ht hu
  have hx := chi_pos ht
  have hg := grid_nonneg (x:=5*chi t) (y:=10*remainder t-5)
    (by positivity) (by linarith) (by linarith) (by linarith) coeffQ
  have hh := mul_nonneg (pow_nonneg hx.le 2) hg
  rw [← capQ_id,rem_reconstruct ht,scale_chi] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by norm_num))

#print axioms capQ_bound

end PlaneBox

end
end Landau.Sharp
