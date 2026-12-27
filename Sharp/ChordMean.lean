module
public import Sharp.ChordGrowth
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

/-- Finite averages, on which all real-valued tests may be used without
any measurability or integrability proviso. -/
structure Avg (α : Type*) where
  val : (α → ℝ) → ℝ
  const : ∀ c, val (fun _ => c) = c
  add : ∀ f g, val (fun x => f x + g x) = val f + val g
  mul : ∀ c f, val (fun x => c * f x) = c * val f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → val f ≤ val g

namespace Avg
variable {α β : Type*} (A : Avg α)

instance : CoeFun (Avg α) (fun _ => (α → ℝ) → ℝ) := ⟨Avg.val⟩

def pure (x : α) : Avg α where
  val f := f x
  const _ := rfl
  add _ _ := rfl
  mul _ _ := rfl
  mono h := h x

def all [Fintype α] [Nonempty α] : Avg α where
  val := uniform
  const := uniform_const _
  add := uniform_add
  mul c f := uniform_mul f c
  mono h := uniform_mono h

def bind (B : α → Avg β) : Avg β where
  val f := A fun x => B x f
  const c := by simp only [Avg.const]
  add f g := by simp only [Avg.add]
  mul c f := by simp only [Avg.mul]
  mono h := A.mono fun x => (B x).mono h

def map (F : α → β) : Avg β := A.bind fun x => pure (F x)

theorem sub (f g : α → ℝ) : A (fun x => f x - g x) = A f - A g := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    (A.add f (fun x => -1 * g x)).trans (congrArg (A f + ·) (A.mul (-1) g))

theorem div (f : α → ℝ) (c : ℝ) :
    A (fun x => f x / c) = A f / c := by
  simpa only [div_eq_inv_mul] using A.mul c⁻¹ f

theorem sum {ι : Type*} (S : Finset ι) (f : ι → α → ℝ) :
    A (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, A (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,A.const]
  | @insert i s hi ih => simp only [Finset.sum_insert hi,A.add,ih]

theorem abs {f : α → ℝ} {c : ℝ} (hf : ∀ x, |f x| ≤ c) : |A f| ≤ c := by
  have h₁ := A.mono (f := fun _ => -c) (g := f) (fun x => (abs_le.mp (hf x)).1)
  have h₂ := A.mono (f := f) (g := fun _ => c) (fun x => (abs_le.mp (hf x)).2)
  rw [A.const] at h₁ h₂
  exact abs_le.mpr ⟨h₁,h₂⟩

theorem square (f : α → ℝ) : A f ^ 2 ≤ A (fun x => f x ^ 2) := by
  have h := A.mono (f := fun x => 2 * A f * f x - A f ^ 2)
    (g := fun x => f x ^ 2) (fun x => by linarith only [sq_nonneg (f x-A f)])
  rw [A.sub,A.mul,A.const] at h
  linarith

theorem pair (p : α → Space d) (x : Space d) :
    pairV (fun i => A fun y => p y i) x = A (fun y => pairV (p y) x) := by
  simp only [pairV]
  rw [A.sum Finset.univ (fun i y => p y i*x i)]
  exact Finset.sum_congr rfl fun i _ => by
    simpa only [mul_comm (x i)] using (A.mul (x i) (fun y => p y i)).symm

end Avg

abbrev History (d : ℕ) := List (Event d)

def paths (d : ℕ) [NeZero d] : ℕ → Avg (History d)
  | 0 => Avg.pure []
  | k+1 => Avg.all.bind fun a => (paths d k).map (fun w => a :: w)

theorem paths_succ [NeZero d] (k : ℕ) (f : History d → ℝ) :
    paths d (k+1) f = uniform (fun a => paths d k (fun w => f (a::w))) := rfl

theorem paths_congr [NeZero d] {k : ℕ} {f g : History d → ℝ}
    (h : ∀ w, w.length = k → f w = g w) : paths d k f = paths d k g := by
  induction k generalizing f g with
  | zero => exact h [] rfl
  | succ k ih =>
    rw [paths_succ,paths_succ]
    exact congrArg uniform (funext fun a => ih fun w hw => h (a::w) (by simp [hw]))

theorem paths_mono [NeZero d] {k : ℕ} {f g : History d → ℝ}
    (h : ∀ w, w.length = k → f w ≤ g w) : paths d k f ≤ paths d k g := by
  induction k generalizing f g with
  | zero => exact h [] rfl
  | succ k ih =>
    rw [paths_succ,paths_succ]
    exact uniform_mono fun a => ih fun w hw => h (a::w) (by simp [hw])

#print axioms paths_mono

end Chord

end
end Landau.Sharp
