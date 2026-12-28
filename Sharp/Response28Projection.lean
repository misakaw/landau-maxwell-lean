module
public import Sharp.Response28First
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk Landau.Velocity.Atom
open MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Dual
namespace Ray

variable {d : ℕ} [NeZero d] {μ : Measure (Space d)}
variable {ι : Type*} [Fintype ι]

/-- The weighted first moment of a cloud after deleting the `k`-th coordinate. -/
def offMean (A : Cloud ι d) (k : Fin d) : Space d := fun i =>
  if i = k then 0 else ∑ a, A.p a * A.z a i

omit [NeZero d] in
private theorem avg_off_sq (z : Space d) (k : Fin d) :
    avg (fun j => z j * Shift.off k z j) =
      avg (fun j => if j = k then 0 else z j ^ 2) := by
  unfold avg
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hjk : j = k
  · subst j
    simp [Shift.off_axis]
  · have hcoord : Shift.off k z j = z j := by
      simp [Shift.off, Landau.Velocity.e, Ne.symm hjk]
    change z j * Shift.off k z j = if j = k then 0 else z j ^ 2
    rw [hcoord]
    simp [hjk]
    ring

theorem action_off_linear (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (hr : Rich μ) (b z : Space d) (k : Fin d) (t : ℝ) (ht : 0 ≤ t) :
    action μ z (Shift.off k z) t (fun x => ∑ i, b i*x i) =
      Real.exp (-2*t) * ∑ i, b i * (if i = k then 0 else z i) := by
  rw [action_linear E hd hs hr b z (Shift.off k z) t ht]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hik : i = k
  · subst i
    simp [Shift.off_axis]
  · have hcoord : Shift.off k z i = z i := by
      simp [Shift.off, Landau.Velocity.e, Ne.symm hik]
    rw [hcoord]
    simp [hik]

theorem action_off_quadratic (E : Experiment d) (hd : 2 ≤ d)
    (hs : Standard μ) (hr : Rich μ) (z : Space d) (k : Fin d)
    (q : Space d) (t : ℝ) (ht : 0 ≤ t) :
    action μ z (Shift.off k z) t (quad q) =
      ∑ i, q i * J z (Shift.off k z) t i :=
  action_quadratic E hd hs hr ht q

omit [NeZero d] in
theorem J_off_axis (z : Space d) (k : Fin d) (t : ℝ) :
    J z (Shift.off k z) t k =
      avg (fun j => if j = k then 0 else z j ^ 2) *
        (Real.exp (-2*t) - Real.exp (-(fast d)*t)) := by
  unfold J
  rw [avg_off_sq]
  rw [Shift.off_axis]
  ring

omit [NeZero d] in
theorem J_off_transverse (z : Space d) (k i : Fin d) (hik : i ≠ k) (t : ℝ) :
    J z (Shift.off k z) t i =
      avg (fun j => if j = k then 0 else z j ^ 2) * Real.exp (-2*t) +
        (z i ^ 2 - avg (fun j => if j = k then 0 else z j ^ 2)) *
          Real.exp (-(fast d)*t) := by
  unfold J
  rw [avg_off_sq]
  have hcoord : Shift.off k z i = z i := by
    simp [Shift.off, Landau.Velocity.e, Ne.symm hik]
  rw [hcoord]
  ring

theorem pool_action_linear_projection {ι : Type*} [Fintype ι]
    (A : Cloud ι d) (E : Experiment d) (hd : 2 ≤ d)
    (hs : Standard A.start) (hr : Rich A.start)
    (k : Fin d) (b : Space d) (t : ℝ) (ht : 0 ≤ t) :
    ∑ a, A.p a * action A.start (A.z a) (Shift.off k (A.z a)) t
      (fun x => ∑ i, b i*x i) =
      Real.exp (-2*t) * ∑ i, b i * offMean A k i := by
  have hcoord (a : ι) (i : Fin d) :
      Shift.off k (A.z a) i = if i = k then 0 else A.z a i := by
    by_cases hik : i = k
    · subst i
      simp [Shift.off_axis]
    · have h : Shift.off k (A.z a) i = A.z a i := by
        simp [Shift.off, Landau.Velocity.e, Ne.symm hik]
      simp [hik, h]
  calc
    ∑ a, A.p a * action A.start (A.z a) (Shift.off k (A.z a)) t
        (fun x => ∑ i, b i*x i) =
      ∑ a, A.p a * (Real.exp (-2*t) *
        ∑ i, b i * Shift.off k (A.z a) i) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [action_linear E hd hs hr b (A.z a) (Shift.off k (A.z a)) t ht]
    _ = ∑ a, ∑ i, Real.exp (-2*t) *
        (b i * (A.p a * Shift.off k (A.z a) i)) := by
          apply Finset.sum_congr rfl
          intro a ha
          calc
            A.p a * (Real.exp (-2*t) *
                ∑ i, b i * Shift.off k (A.z a) i) =
              A.p a * ∑ i, Real.exp (-2*t) *
                (b i * Shift.off k (A.z a) i) := by rw [Finset.mul_sum]
            _ = ∑ i, Real.exp (-2*t) *
                (b i * (A.p a * Shift.off k (A.z a) i)) := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
    _ = ∑ i, ∑ a, Real.exp (-2*t) *
        (b i * (A.p a * Shift.off k (A.z a) i)) := Finset.sum_comm
    _ = ∑ i, Real.exp (-2*t) *
        (b i * ∑ a, A.p a * Shift.off k (A.z a) i) := by
          apply Finset.sum_congr rfl
          intro i hi
          calc
            ∑ a, Real.exp (-2*t) *
                (b i * (A.p a * Shift.off k (A.z a) i)) =
              ∑ a, (Real.exp (-2*t) * b i) *
                (A.p a * Shift.off k (A.z a) i) := by
                  apply Finset.sum_congr rfl
                  intro a ha
                  ring
            _ = (Real.exp (-2*t) * b i) *
                ∑ a, A.p a * Shift.off k (A.z a) i := (Finset.mul_sum ..).symm
            _ = Real.exp (-2*t) *
                (b i * ∑ a, A.p a * Shift.off k (A.z a) i) := by ring
    _ = Real.exp (-2*t) * ∑ i, b i * offMean A k i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          have hsum : (∑ a, A.p a * Shift.off k (A.z a) i) = offMean A k i := by
            unfold offMean
            by_cases hik : i = k
            · subst i
              simp [Shift.off_axis]
            · simp [hik, hcoord]
          rw [hsum]

theorem pool_action_quadratic_projection {ι : Type*} [Fintype ι]
    (A : Cloud ι d) (E : Experiment d) (hd : 2 ≤ d)
    (hs : Standard A.start) (hr : Rich A.start)
    (k : Fin d) (q : Space d) (t : ℝ) (ht : 0 ≤ t) :
    ∑ a, A.p a * action A.start (A.z a) (Shift.off k (A.z a)) t (quad q) =
      ∑ i, q i * Jpool A.start k t i := by
  calc
    ∑ a, A.p a * action A.start (A.z a) (Shift.off k (A.z a)) t (quad q) =
        ∑ a, A.p a * change A.start (A.z a) (Shift.off k (A.z a)) t (quad q) 1 := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [action_off_quadratic E hd hs hr (A.z a) k q t ht,
            change_quad_eq_J hd hs hr (A.z a) (Shift.off k (A.z a)) q t ht]
    _ = ∑ i, q i * Jpool A.start k t i :=
      pool_change_quad_eq_Jpool A hd hs hr k q t ht

omit [NeZero d] in
theorem Jpool_axis (μ : Measure (Space d)) (k : Fin d) (t : ℝ) :
    Jpool μ k t k =
      avg (fun j => if j = k then 0 else diagonal μ j) *
        (Real.exp (-2*t) - Real.exp (-(fast d)*t)) := by
  simp [Jpool]
  ring

omit [NeZero d] in
theorem Jpool_transverse (μ : Measure (Space d)) (k i : Fin d) (hik : i ≠ k)
    (t : ℝ) :
    Jpool μ k t i =
      avg (fun j => if j = k then 0 else diagonal μ j) * Real.exp (-2*t) +
        (diagonal μ i - avg (fun j => if j = k then 0 else diagonal μ j)) *
          Real.exp (-(fast d)*t) := by
  unfold Jpool
  rw [ite_eq_right hik]

end Ray
end Dual
end
end Landau.Sharp
