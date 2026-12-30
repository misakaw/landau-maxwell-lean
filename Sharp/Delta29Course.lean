module
public import Sharp.Crate29All
public import Sharp.Calm29Chart
public import Sharp.Deficit29BarrierCourse
public import Sharp.Market29Outcome
public import Sharp.Facet29Weights
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Delta
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open BeamModel (beta)
open Vista (Strip clock damp normFactor)
open Crate (radius)
variable {q : ℕ} {T t δ v j ξ : ℝ}

open Crate.Catalog (grid)
open Splice (ID Course)
variable {b : Bool} {m : ℝ → ID → ℝ}

/-- The normalized fourth-order enclosure holds for every solution
of either finite moment system on the whole clock interval. -/
theorem reference (hd : 4 ≤ q+1) (hs : t ∈ Ioc (0:ℝ) radius)
    (hc : Sill.Smooth (Rill.profile (q+1) t))
    (hm : Course q (Rill.profile (q+1) t) b m) :
    Market.Approx (grid b) (6*beta (q+1)-1) (t/radius) (beta (q+1)) (m 1) := by
  have hp : 0 < radius := by norm_num [radius]
  have hj : beta (q+1) = (q:ℝ)⁻¹ := by rw [ShadowLaw.beta_eq,one_div]
  have ht := div_pos hs.1 hp
  have hz := fun i => Crate.passed (Crate.checked b i)
  have ha := fun i => (hz i).1
  refine Crate.deficit29_course_endpoint_bound hj (Rectangle.small hd).1 ht hc hm ha
    (fun i => (hz i).2.2 _ (Calm.center_bound hd) _ _) ?_
  exact fun r hr i => (Calm.chart hd hs hr).row_bound (mul_pos ht hr.1) hj ha (hz i).2.1

theorem endpoint (hu : Strip (q+1) T δ v) (hξ : ξ ∈ Ioc 0 (scale T))
    (hm : Course q (Rill.profile (q+1) (Intrinsic.width (q+1) ξ)) b m) :
    Market.Approx (grid b) (6*beta (q+1)-1) (Intrinsic.width (q+1) ξ/radius)
      (beta (q+1)) (m 1) := by
  have hi : ξ ∈ Ioo (0:ℝ) 1 := ⟨hξ.1,hξ.2.trans_lt (Hinge.scale_valid hu.time).2⟩
  refine reference hu.dim (Facet.rectangle hu hξ).1 ?_ hm
  exact Rill.smooth_profile (fun _ hr => Rill.valid hu.dim hi hr)

#print axioms endpoint

end Delta
end
end Landau.Sharp
