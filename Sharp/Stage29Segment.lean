module
public import Sharp.Stage29Bound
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

/-- A step uses its exact exponentially weighted diagonal heat.
The last inequality preserves an arbitrary common trace cap. -/
structure Supply (z : Space d) (t r : ℝ) : Prop where
  time : 0 < t
  pos : ∀ i, 0 < z i
  upper : ∀ i, z i ≤ r+1
  cap : Real.exp (-2*t)*r + t*(∑ i, 2*z i) ≤ r

namespace State
variable {X : State d}

theorem Fits.inject (h : X.Fits r) (hz : Supply z t r) (hs : s ∈ Icc 0 t) :
    ((X.drift t).inject z s).Fits r := by
  have hm := h.drift hz.time.le
  refine ⟨hm.ready.inject (fun i => mul_pos zero_lt_two (hz.pos i)) hs.1,hm.mean,?_⟩
  simp only [State.inject,State.drift,Matrix.trace_add,Matrix.trace_smul,
    Matrix.trace_diagonal,smul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left h.trace (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right hs.2
      (Finset.sum_nonneg fun i _ => (mul_pos zero_lt_two (hz.pos i)).le))).trans hz.cap

theorem Fits.strict (h : X.Fits r) (hz : Supply z t r) :
    ((X.drift t).inject z t).Q.PosDef :=
  Matrix.PosDef.posSemidef_add (h.drift hz.time.le).ready.psd
    ((Matrix.PosDef.diagonal (fun i => mul_pos zero_lt_two (hz.pos i))).smul hz.time)

theorem Fits.spin_path (h : X.Fits r) (ha : Roll.Simple A) (ht : 0 ≤ t)
    (hb : ∀ i j, |A i j| ≤ r+1) :
    Segment X.out (X.spin A t).out A 0 t (r+1) := by
  refine ⟨fun s => (X.spin A s).out,
    ⟨ht,⟨fun s => (X.spin A s).m,fun s => (X.spin A s).Q,
      fun s _ => ⟨(h.spin ha s).ready.wick _,X.spin_dot ha s⟩⟩,
      fun s _ => (h.spin ha s).bounded,hb,fun _ => ?_⟩,by simp,rfl⟩
  rw [Pi.zero_apply,abs_zero]
  exact add_nonneg h.nn zero_le_one

theorem Fits.drift_path (h : X.Fits r) (ht : 0 ≤ t) :
    Segment X.out (X.drift t).out (-1) 0 t (r+1) := by
  refine ⟨fun s => (X.drift s).out,
    ⟨ht,⟨fun s => (X.drift s).m,fun s => (X.drift s).Q,
      fun s hs => ⟨(h.drift hs.1).ready.wick _,X.drift_dot s⟩⟩,
      fun s hs => (h.drift hs.1).bounded,?_,fun _ => ?_⟩,by simp,rfl⟩
  · intro i j
    rw [Matrix.neg_apply,abs_neg,Matrix.one_apply]
    split
    · rw [abs_one]
      exact le_add_of_nonneg_left h.nn
    rw [abs_zero]
    exact add_nonneg h.nn zero_le_one
  rw [Pi.zero_apply,abs_zero]
  exact add_nonneg h.nn zero_le_one

theorem Fits.inject_path (h : X.Fits r) (hz : Supply z t r) :
    Segment (X.drift t).out ((X.drift t).inject z t).out 0 z t (r+1) := by
  refine ⟨fun s => ((X.drift t).inject z s).out,
    ⟨hz.time.le,⟨fun s => ((X.drift t).inject z s).m,
      fun s => ((X.drift t).inject z s).Q,
      fun s hs => ⟨(h.inject hz hs).ready.wick _,(X.drift t).inject_dot z s⟩⟩,
      fun s hs => (h.inject hz hs).bounded,fun _ _ => ?_,fun i => ?_⟩,by simp,rfl⟩
  · rw [Matrix.zero_apply,abs_zero]
    exact add_nonneg h.nn zero_le_one
  rw [abs_of_pos (hz.pos i)]
  exact hz.upper i

end State

#print axioms State.Fits.strict
#print axioms State.Fits.spin_path
#print axioms State.Fits.drift_path
#print axioms State.Fits.inject_path

end Stage
end
end Landau.Sharp
