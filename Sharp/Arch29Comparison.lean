module
public import Sharp.Arch29Join
public import Sharp.Rim29Difference
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Arch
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
open Branch Stage Roll
open Rim (Orth orbit later)
open Trace29 (pathHeatStep pathDriftStep rotatedFamily physicalStepVariance)
variable {m : Mesh d T} {w : m.Words}
open Vista (bill mass travelTime)
variable {ι : Type*} [Fintype ι] {J : Cloud ι d} {M : Space d} {ε η : ℝ}

def paths (J : Cloud ι d) (k : Fin d) (g : Grid T) (M : Space d) (i : ι) :=
  track (Flux.mesh J.start g) k (J.z i) (diffusivity J.start k) M

/-- Price in the units of the physical axial score. -/
def signal (J : Cloud ι d) (k : Fin d) (g : Grid T) (ξ : ℝ) :=
  price d (diffusivity J.start k) T * Sway.average J.p (paths J k g 0) k ξ

def rate (J : Cloud ι d) (k : Fin d) (g : Grid T) (M : Space d) (ξ : ℝ) :=
  ∑ i, J.p i * (paths J k g M i).rate ξ

theorem signal_eq (J : Cloud ι d) (k : Fin d) (g : Grid T) (M : Space d) (ξ : ℝ) :
    signal J k g ξ =
      price d (diffusivity J.start k) T * Sway.average J.p (paths J k g M) k ξ :=
  rfl

theorem signal_end (hu : Strip d T (diffusivity J.start k) v) (g : Grid T) :
    signal J k g (scale T) = Rim.middle J k g := by
  rw [signal,Sway.average,Rim.middle,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [center hu.dim hu.time hu.short (Ioc_subset_Icc_self hu.range)
    (Flux.mesh J.start g) k (J.z i) 0,mul_left_comm]
  rfl

theorem bounded_path (hu : Strip d T (diffusivity J.start k) v)
    (hg : Flux.increasing g) (hs : 0 < s) (hξ : ξ ∈ Icc s (scale T))
    (M : Space d) (i : ι) :
    (paths J k g M i).BoundedAt k M 1 (Rim.amplitude T k (J.z i)) ξ := by
  have hh : scale T < 1/10 := by linarith only [hu.hi,hu.pos]
  exact bounded hu.dim hu.time hg (Ioc_subset_Icc_self hu.range)
    ⟨hs.trans_le hξ.1,hξ.2.trans_lt hh⟩ k _ _

def charge (d : ℕ) (δ T v η : ℝ) :=
  price d δ T * scale T * Real.sqrt ((5/4+η)*(2*1*mass (beta d) (travelTime T) v)) +
    (bill d T v + η)

theorem comparison (hs : Standard J.start) (hu : Strip d T (diffusivity J.start k) v)
    (hg : Flux.increasing g) (ht : s ∈ Ioc 0 (scale T)) (hm : 0 ≤ M k)
    (he : 0 ≤ η) (ha : signal J k g s ≤ bill d T v + η)
    (hr : ∀ ξ ∈ Icc s (scale T), rate J k g M ξ ≤ 5/4+η) :
    Rim.middle J k g ≤ charge d (diffusivity J.start k) T v η := by
  have hd : 2 ≤ d := by have := hu.dim; omega
  have hf := hu.fpos
  have hb : 0 ≤ bill d T v := mul_nonneg (Real.sqrt_nonneg _) hu.pos.le
  rw [signal_eq J k g M, mul_comm,← le_div_iff₀ hf] at ha
  have hl := Sway.integrate (fun i => (J.positive i).le)
    (fun i => Rim.amplitude_nn hd hu.time.le k (J.z i)) zero_lt_one ht.2 hm
    (div_nonneg (add_nonneg hb he) hf.le) ha (fun _ hx => bounded_path hu hg ht.1 hx M)
    hr (Rim.amplitude_sum hs hu).le
  have hh := mul_le_mul_of_nonneg_left hl hf.le
  rw [mul_add,mul_div_cancel₀ _ hf.ne',← signal_eq J k g M,signal_end hu] at hh
  unfold charge
  linarith only [hh,mul_nonneg (mul_nonneg hf.le (Real.sqrt_nonneg
    ((5/4+η)*(2*1*mass (beta d) (travelTime T) v)))) ht.1.le]

#print axioms bounded_path
#print axioms comparison

end Arch
end
end Landau.Sharp
