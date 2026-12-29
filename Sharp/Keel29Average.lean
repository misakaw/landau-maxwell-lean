module
public import Sharp.Keel29Price
public import Sharp.Arch29Comparison
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Keel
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

theorem commute {α : Type*} [Fintype α] (p : ι → ℝ) (F : ι → α → ℝ) :
    (∑ i, p i * 𝔼 a, F i a) = 𝔼 a, ∑ i, p i * F i a := by
  simp only [Fintype.expect_eq_sum_div_card,← mul_div_assoc,← Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm]

def total (m : Mesh d T) (k : Fin d) (δ ξ : ℝ) (M D : Space d) (A : m.Words → Mat d) :=
  𝔼 w : m.Words, averaged m k w δ ξ M D (A w)

theorem tag_total (hs : Standard J.start) (hd : 4 ≤ d) (hT : 0 < T)
    (hg : Flux.increasing m.grid) (hξ : ξ ∈ Ioo (0:ℝ) 1) (hδ : δ ∈ Icc 0 (scale T))
    (k : Fin d) (M : Space d) (A : m.Words → Mat d) :
    (∑ i, J.p i * 𝔼 w, priceAt m k w δ ξ M (J.z i) (A w)) =
      total m k δ ξ M (Velocity.diagonal J.start) A := by
  rw [commute J.p (fun i w => priceAt m k w δ ξ M (J.z i) (A w))]
  simp only [total,price_sum hs hd hT hg hξ hδ]

/-- A normalized trajectory uses the physical time grid and the
designated initial diffusivity. The heat entries of the outer mesh
do not enter its rotations or its prescribed diagonal increments. -/
def skeleton (d : ℕ) (g : Grid T) : Mesh d T := ⟨g,0⟩

def exactCost (k : Fin d) (g : Grid T) (δ ξ : ℝ) (M D : Space d) :=
  total (skeleton d g) k δ ξ M D (fun w => (Arch.spread (skeleton d g) k w δ ξ)⁻¹)

theorem exact_rate (hs : Standard J.start) (hu : Strip d T (diffusivity J.start k) v)
    (hg : Flux.increasing g) (hξ : ξ ∈ Ioc 0 (scale T)) (M : Space d) :
    Arch.rate J k g M ξ =
      exactCost k g (diffusivity J.start k) ξ M (Velocity.diagonal J.start) := by
  let m := Flux.mesh J.start g
  let δ := diffusivity J.start k
  have hx : ξ ∈ Ioo (0:ℝ) 1 := ⟨hξ.1,by linarith only [hξ.2,hu.short]⟩
  simp only [Arch.rate,Arch.paths,rate_single]
  exact tag_total hs hu.dim hu.time (m:=m) hg hx (Ioc_subset_Icc_self hu.range)
    k M (fun w => (Arch.spread m k w δ ξ)⁻¹)

#print axioms tag_total
#print axioms exact_rate

end Keel
end
end Landau.Sharp
