module
public import Sharp.Vane29Packet
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Beryl
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}
open Flex (Mat)
open Sway (Track changeCov changeVec)
open scoped Matrix MatrixOrder
variable {x z L : Space d} {k : Fin d} {Q : Mat d}
open Branch (Mesh)
open Rim (Orth orbit later)
open Trace29 (pathHeatStep pathDriftStep rotatedFamily physicalStepVariance)
variable {m : Mesh d T} {w : m.Words}
open Arch (amount time start output point spread subtract scaleAt)
variable {ι : Type*} [Fintype ι] {J : Cloud ι d} {M : Space d} {ε η : ℝ}
open scoped BigOperators
open Arch (raw units raw_upper raw_floor)
open Keel (low high)
variable {b : Fin d} {W B : ℝ}
open Glide (Packet)
variable {μ : Measure (Space d)} {G : ℕ → Grid T} {a : ℕ → ℝ}
open Vista (travelTime loadAt spreadAt coldAt)
open Vane (packet sequence)
variable {A D r H : ℝ}

def allowance (T : ℝ) (k : Fin d) (x : Space d) :=
  (beta d*loadAt k T x/(1+beta d)) * (scale T/(1-scale T)*Vista.factor (beta d))

def variance (T : ℝ) (k : Fin d) (x : Space d) := 10/3*allowance T k x

def bound (T : ℝ) (k : Fin d) (x : Space d) :=
  Real.sqrt (Rim.amplitude T k x*variance T k x)

theorem amplitude_eq (T : ℝ) (k : Fin d) (x : Space d) :
    Rim.amplitude T k x = travelTime T*loadAt k T x := by
  rw [Rim.amplitude,travelTime,loadAt,div_mul_div_comm,sq]

theorem allowance_nn (hd : 4 ≤ d) (ht : 0 < T) (k : Fin d) (x : Space d) :
    0 ≤ allowance T k x := by
  have hj := Rectangle.small hd
  have hh := hj.1
  have hb := Vista.load_nonneg hd ht k x
  have hy := Rectangle.positive ht
  have hu := Rectangle.remaining T
  have hf := Vista.factor_nonneg hj
  unfold allowance
  positivity

theorem variance_nn (hd : 4 ≤ d) (ht : 0 < T) (k : Fin d) (x : Space d) :
    0 ≤ variance T k x :=
  mul_nonneg (by norm_num) (allowance_nn hd ht k x)

/-- The comparison only needs the variance of the full motion. No
conditional orthogonal decomposition of the motion is required. -/
theorem price_bound (hu : Strip d T δ v) (k : Fin d) (x : Space d) :
    price d δ T * bound T k x ≤ Vista.lead (beta d) (travelTime T) (scale T) *
      (loadAt k T x/(1+beta d)) := by
  have hv := variance_nn hu.dim hu.time k x
  have ha := Rim.amplitude_nn (by have := hu.dim;omega) hu.time.le k x
  refine Vista.projected (Rectangle.small hu.dim)
    ⟨(Rectangle.positive hu.time).le,hu.short⟩
    (Vista.price_bound hu.dim hu.time (Ioc_subset_Icc_self hu.range)).2
    (Vista.load_nonneg hu.dim hu.time k x) hu.vpos.le (L:=1) le_rfl
    (W:=allowance T k x) le_rfl (D:=Real.sqrt (variance T k x))
    (Real.sq_sqrt hv).le ?_
  rw [mul_pow,bound,Real.sq_sqrt (mul_nonneg ha hv),Real.sq_sqrt hv,div_one,amplitude_eq]
  exact le_of_eq (by ring)

#print axioms price_bound

end Beryl
end
end Landau.Sharp
