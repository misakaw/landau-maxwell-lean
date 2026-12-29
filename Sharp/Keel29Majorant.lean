module
public import Sharp.Keel29Average
public import Sharp.Keel29Chord
public import Sharp.Arch29Separate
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
open Arch (raw units raw_upper raw_floor)

def bound (k : Fin d) (g : Grid T) (δ ξ : ℝ) (M D : Space d) :=
  total (skeleton d g) k δ ξ M D (kernel (skeleton d g) k δ ξ)

theorem rate_le_bound (hs : Standard J.start) (hu : Strip d T (diffusivity J.start k) v)
    (hg : Flux.increasing g) (hξ : ξ ∈ Ioc 0 (scale T)) (M : Space d) :
    Arch.rate J k g M ξ ≤
      bound k g (diffusivity J.start k) ξ M (Velocity.diagonal J.start) := by
  let m := Flux.mesh J.start g
  let δ := diffusivity J.start k
  have hx : ξ ∈ Ioo (0:ℝ) 1 := ⟨hξ.1,by linarith only [hξ.2,hu.short]⟩
  have hd := Ioc_subset_Icc_self hu.range
  have he := tag_total hs hu.dim hu.time (m:=m) hg hx hd k M (kernel m k δ ξ)
  refine le_trans ?_ he.le
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (J.positive i).le
  rw [Arch.paths,rate_single]
  exact Finset.expect_le_expect fun w _ =>
    path_bound hu.dim hu.time hd hx (hξ.2.trans hu.short) m k w M (J.z i)

/-- The positive-parameter target only uses the diagonal second moments
of the initial law, and an affine precision majorant in place of inversion. -/
def Target (k : Fin d) (T δ : ℝ) (M D : Space d) : Prop :=
  ∀ (G : ℕ → Grid T), Arch.Small T G → ∀ (u : ℕ → ℝ) (ξ : ℝ),
    (∀ n, u n ∈ Ioc 0 (scale T)) → ξ ∈ Ioc 0 (scale T) →
    Tendsto u atTop (𝓝 ξ) → ∀ ε, 0 < ε →
      ∀ᶠ n in atTop, bound k (G n) δ (u n) M D ≤ 5/4+ε

theorem Target.positive (hs : Standard J.start)
    (hu : Strip d T (diffusivity J.start k) v)
    (h : Target k T (diffusivity J.start k) M (Velocity.diagonal J.start)) :
    Arch.AtPositive J k T M := by
  intro G hg u ξ hv hx ht ε he
  filter_upwards [h G hg u ξ hv hx ht ε he] with n hn
  exact (rate_le_bound hs hu (hg.1 n) (hv n) M).trans hn

#print axioms rate_le_bound
#print axioms Target.positive

end Keel
end
end Landau.Sharp
