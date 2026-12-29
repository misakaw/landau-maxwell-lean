module
public import Sharp.Arch29Separate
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

theorem AtZero.initial (h : AtZero J k T v) (ht : 0 < T) : Initial J k T v := by
  intro ε he
  by_contra! hf
  let z (n : ℕ) := 1/((n:ℝ)+1)
  have hp (n : ℕ) : 0 < z n := by unfold z; positivity
  let u (n : ℕ) := scale T * z n
  have hu (n) : u n ∈ Ioc 0 (scale T) := by
    have hl := Rectangle.positive ht
    exact ⟨mul_pos hl (hp n),mul_le_of_le_one_right hl.le
      ((div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by simp))⟩
  choose η hη hb using fun n => hf _ (hu n)
  choose G hg using fun n => Flux.tiny_grid ht (lt_min (hp n) (hη n))
  have hz : Tendsto z atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hi : Small T G := small_of_tiny hz fun n i hi =>
    ⟨(hg n i hi).1,(lt_min_iff.mp (hg n i hi).2).1⟩
  have hc : Tendsto u atTop (𝓝 0) := by simpa only [mul_zero] using hz.const_mul (scale T)
  obtain ⟨n,hn⟩ := (h G hi u hu hc ε he).exists
  exact (hb n (G n) fun i hi => ⟨(hg n i hi).1,(lt_min_iff.mp (hg n i hi).2).2⟩).not_ge hn

/-- It suffices to estimate the two sequential limits. Neither statement
quantifies a rate of convergence at the zero endpoint. -/
theorem of_limits (ha : AtZero J k T v) (hr : AtPositive J k T M)
    (ht : 0 < T) (hm : 0 ≤ M k) : Tests J k T v :=
  split (ha.initial ht) hr.rates hm

#print axioms AtZero.initial
#print axioms of_limits

end Arch
end
end Landau.Sharp
