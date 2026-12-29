module
public import Sharp.Stage29Step
public import Sharp.Roll29Leading
public import Mathlib.Algebra.Order.BigOperators.Expect
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Stage
variable {d : ℕ}

open Flex (Mat)
open scoped Matrix
variable {A B Q : Mat d} {Y u z : Space d} {i j k : Fin d} {s t : ℝ}
open Seed
open March (Readout)
open Landau.Sharp.Dual
variable {n : ℕ} {f : Space d → ℝ} {r c : ℝ}
open scoped BigOperators
open Roll
variable {h τ : ℝ} {x M : Space d}

theorem average_error {α : Type*} [Fintype α] [Nonempty α] (F G : α → ℝ)
    (h : ∀ i, |F i - G i| ≤ c) : |(𝔼 i, F i) - 𝔼 i, G i| ≤ c := by
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty (fun i _ => h i))

namespace State
variable {X : State d}

theorem Fits.ordinary (hx : X.Fits r) (hd : 2 ≤ d) (hr : Limits k x r) (hz : Supply z h r)
    (hh : h ≤ 1) (hm : Near z M (radius r h) (r+1)) (hf : Control f (r+1) c) :
    |(𝔼 u, (X.step k h z u).out.eval f) - (X.out.eval f +
      h*X.out.eval (Velocity.backward M f))| ≤ 11*c*radius r h^3 := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  obtain ⟨n,hf'⟩ := hf.poly
  have he := leading_avg hd k hz.time.le M X.out (fun p => (X.first k h p).out) hf'
  rw [← he]
  exact average_error _ _ fun u =>
    (hx.pass hd hr hz u).ordinary (hr.bounds hd ⟨hz.time.le,hh⟩) hm hf

theorem Fits.signed (hx : X.Fits r) (hd : 2 ≤ d) (hr : Limits k x r) (hz : Supply z h r)
    (hh : h ≤ 1) (hf : Control f (r+1) c) :
    |(𝔼 u : Draw d, stepSignal k x h u.2*(X.step k h z u).out.eval f) -
      h*(4/order d*X.out.eval (SplitHeat.Hot.twist k (SplitHeat.Hot.arm k x) f))| ≤
      4*c*radius r h^3 := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  obtain ⟨n,hf'⟩ := hf.poly
  have he := signed_avg hd k x hz.time.le X.out (fun p => (X.first k h p).out) hf'
  rw [← he]
  exact average_error _ _ fun u =>
    (hx.pass hd hr hz u).signed (hr.bounds hd ⟨hz.time.le,hh⟩) (hr.signal h u.2) hf

end State

#print axioms State.Fits.ordinary
#print axioms State.Fits.signed

end Stage
end
end Landau.Sharp
