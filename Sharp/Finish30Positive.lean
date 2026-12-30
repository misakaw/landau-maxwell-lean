module
public import Sharp.Finish30Account
public import Sharp.Finish30Parameters
public import Sharp.Quoted30Evaluate
public import Sharp.Aperture30Rill
public import Sharp.LimitCost29Reduction
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Closure
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open BeamModel (beta)
open Vista (Strip clock damp normFactor)
open Crate (radius)
variable {q : ℕ} {T t δ v j ξ : ℝ}

open Basin (z c0)
open Rill (frame)
open Delta (At)
open Ledger (quoteAt)


open Landau.Paper Landau.Paper.TwoBeamAudit

/-- Evaluate the two restored Gaussian charges on the physical frame.
Both widths and all coefficients follow from the strip constraints. -/
theorem positive_succ (hu : Strip (q+1) T δ v) (hξ : ξ ∈ Ioc 0 (scale T))
    (k : Fin (q+1)) (i : Fin q) :
    LimitCost.amountAt k (k.succAbove i) T δ ξ (2/5) 0 ≤ 2 := by
  have hd := hu.dim
  have : NeZero q := ⟨by omega⟩
  obtain ⟨he,hl⟩ := parameters hu hξ
  have hp := Aperture.rill_strip_precision_main_block hu hξ k
  exact account hu hξ k i he
    (fun a c x => Quoted.adjusted (p := frame (q+1) (δ/scale T) ξ) hp a c x)
    (fun c x => Quoted.variance (p := frame (q+1) (δ/scale T) ξ) hp hl c x)

theorem positive (k : Fin d) (T δ v : ℝ) (hu : Strip d T δ v)
    (i : Fin d) (hi : i ≠ k) (ξ : ℝ) (hξ : ξ ∈ Ioc 0 (scale T)) :
    LimitCost.amountAt k i T δ ξ (2/5) 0 ≤ 2 := by
  cases d with
  | zero => exact Fin.elim0 k
  | succ q =>
    rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j,rfl⟩
    · exact False.elim (hi rfl)
    exact positive_succ hu hξ k j

/-- All positive times, with the original supremum over smooth
strictly positive normalized data, in every dimension at least four. -/
theorem higher (hd : 4 ≤ d) : allTimes d = (d:ℝ≥0∞)+1 := by
  have : NeZero d := ⟨by omega⟩
  exact LimitCost.of_positive hd positive

#print axioms positive_succ
#print axioms positive
#print axioms higher

end Closure
end
end Landau.Sharp
