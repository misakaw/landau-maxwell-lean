module
public import Sharp.Stage29Segment
public import Sharp.Stage29Compose
public import Sharp.Stage29Scale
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

theorem near_of_le (hr : 0 ≤ r) (ht : 0 < τ) (hz : ∀ i, |z i - M i| ≤ r*τ) :
    Near z M τ r := by
  refine ⟨fun i => (z i - M i)/τ,
    ⟨fun i j => by rw [Matrix.zero_apply,abs_zero]; exact hr,?_⟩,?_⟩
  · intro i
    rw [abs_div,abs_of_pos ht]
    exact (div_le_iff₀ ht).mpr (hz i)
  intro i
  rw [mul_div_cancel₀ _ ht.ne']
  ring

namespace State
variable {X : State d}

def first (X : State d) (k : Fin d) (h : ℝ) (p : Pair d) :=
  X.spin (cold k p.1 p.2) (coldAngle d h)

def second (X : State d) (k : Fin d) (h : ℝ) (u : Draw d) :=
  (X.first k h u.1).spin (hot k u.2) (hotAngle h)

def step (X : State d) (k : Fin d) (h : ℝ) (z : Space d) (u : Draw d) :=
  ((X.second k h u).drift h).inject z h

theorem Fits.first (hx : X.Fits r) (k : Fin d) (h : ℝ) (p : Pair d) :
    (X.first k h p).Fits r := hx.spin (cold_simple k p.1 p.2) _

theorem Fits.second (hx : X.Fits r) (hd : 2 ≤ d) (k : Fin d) (h : ℝ) (u : Draw d) :
    (X.second k h u).Fits r :=
  (hx.first k h u.1).spin (hot_simple hd k u.2) _

theorem Fits.step (hx : X.Fits r) (hd : 2 ≤ d) (k : Fin d) (hz : Supply z h r)
    (u : Draw d) : (X.step k h z u).Fits r :=
  (hx.second hd k h u).inject hz (right_mem_Icc.mpr hz.time.le)

theorem Fits.positive (hx : X.Fits r) (hd : 2 ≤ d) (k : Fin d) (hz : Supply z h r)
    (u : Draw d) : (X.step k h z u).Q.PosDef :=
  (hx.second hd k h u).strict hz

theorem Fits.pass (hx : X.Fits r) (hd : 2 ≤ d) (hr : Limits k x r) (hz : Supply z h r)
    (u : Draw d) :
    Pass X.out (X.first k h u.1).out (X.second k h u).out ((X.second k h u).drift h).out
      (X.step k h z u).out (cold k u.1.1 u.1.2) (hot k u.2) z (coldAngle d h)
      (hotAngle h) h (r+1) :=
  ⟨hx.spin_path (cold_simple k u.1.1 u.1.2) (Real.sqrt_nonneg _) (hr.cold _ _),
    (hx.first k h u.1).spin_path (hot_simple hd k _) (Real.sqrt_nonneg _) (hr.hot _),
    (hx.second hd k h u).drift_path hz.time.le,(hx.second hd k h u).inject_path hz⟩

end State

#print axioms State.Fits.pass
#print axioms State.Fits.positive

end Stage
end
end Landau.Sharp
