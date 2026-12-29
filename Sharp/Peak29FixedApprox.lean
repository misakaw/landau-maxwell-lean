module
public import Sharp.Peak29FixedMove
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Peak

open Landau.Velocity.Atom

variable {m d : ℕ}

namespace Fixed
open Landau.Dynamics
variable {t a b c r δ : ℝ} {ν : Curve d} {x : Point m d}

theorem approx [NeZero d] {x : Point m d} (hx : Valid x) :
    ∃ A : ℕ → Cloud (Fin m) d, (∀ n, Standard (A n).start) ∧
      (∀ n, cov (code (A n)) = cov x) ∧
      Tendsto (fun n => code (A n)) atTop (𝓝 x) := by
  classical
  let S : Set (Point m d) := {y | ∃ A : Cloud (Fin m) d, Standard A.start ∧ cov (code A) = cov x ∧ code A = y}
  have hclosure : x ∈ closure S := by
    rw [mem_closure_iff]
    intro U hU hxU
    obtain ⟨y,hyU,hy,h0,hyp⟩ := fill hx U hU hxU
    obtain ⟨z,hzU,hz,h1,hzp,hzs⟩ := separate hy hyp U hU hyU
    let A : Cloud (Fin m) d := cloudOfPoint z hz hzp hzs
    have hstd : Standard A.start := by
      simpa [A] using cloudOfPoint_standard hz hzp hzs
    have hcode : code A = z := by
      simpa [A] using code_cloudOfPoint hz hzp hzs
    exact ⟨z, ⟨hzU, ⟨A,hstd,by rw [hcode,h1,h0],hcode⟩⟩⟩
  have hmetric : ∀ ε > (0:ℝ), ∃ y ∈ S, dist x y < ε :=
    Metric.mem_closure_iff.mp hclosure
  let r : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  have hrpos (n : ℕ) : 0 < r n := by positivity
  choose y hyS hydist using fun n => hmetric (r n) (hrpos n)
  have hyconv : Tendsto y atTop (𝓝 x) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hrconv : Tendsto r atTop (𝓝 0) := by
      unfold r
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hevent : ∀ᶠ n in atTop, r n < ε := hrconv.eventually (Iio_mem_nhds hε)
    filter_upwards [hevent] with n hn
    rw [dist_comm]
    exact (hydist n).trans hn
  choose A hA hc hcode using hyS
  refine ⟨A,hA,hc,?_⟩
  simpa only [hcode] using hyconv

#print axioms approx

end Fixed
end Peak
end
end Landau.Sharp
