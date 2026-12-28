module
public import Sharp.Poly28Operator
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

def tests (d n : ℕ) : Submodule ℝ (Space d → ℝ) where
  carrier := {f | Poly n f}
  zero_mem' := Poly.const n 0
  add_mem' := fun hf hg => Poly.add hf hg
  smul_mem' := fun a _ hf => Poly.smul a hf

abbrev Trial (d n : ℕ) := ↥(tests d n)

theorem trial_poly (f : Trial d n) : Poly n (f : Space d → ℝ) := f.2

def raise (i : Fin d) : (Space d → ℝ) →ₗ[ℝ] (Space d → ℝ) where
  toFun f v := v i * f v
  map_add' := fun f g => by ext v; simp [mul_add]
  map_smul' := fun a f => by ext v; simp [mul_left_comm]

def hull (d : ℕ) : ℕ → Submodule ℝ (Space d → ℝ)
  | 0 => Submodule.span ℝ ({(fun _ => (1:ℝ))} : Set (Space d → ℝ))
  | n+1 => hull d n ⊔ ⨆ i : Fin d, (hull d n).map (raise i)

theorem hull_fg (d n : ℕ) : (hull d n).FG := by
  induction n with
  | zero => exact Submodule.fg_span_singleton _
  | succ n ih =>
    rw [hull]
    exact ih.sup (Submodule.fg_iSup _ fun i => ih.map (raise i))

theorem hull_one (d n : ℕ) : (fun _ : Space d => (1:ℝ)) ∈ hull d n := by
  induction n with
  | zero => exact Submodule.subset_span (Set.mem_singleton _)
  | succ n ih => rw [hull]; exact Submodule.mem_sup_left ih

theorem Poly.in_hull (h : Poly n f) : f ∈ hull d n := by
  induction h with
  | const n a =>
    have he : (fun _ : Space d => a) = a • (fun _ => (1:ℝ)) := by ext; simp
    rw [he]
    exact (hull d n).smul_mem a (hull_one d n)
  | add _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a _ ha => exact Submodule.smul_mem _ a ha
  | step _ ha => rw [hull]; exact Submodule.mem_sup_left ha
  | @coord i n f _ ha =>
    rw [hull]
    exact Submodule.mem_sup_right
      (Submodule.mem_iSup_of_mem i (Submodule.mem_map.mpr ⟨f,ha,rfl⟩))

instance trial_finite (d n : ℕ) : FiniteDimensional ℝ (Trial d n) := by
  have hi : tests d n ≤ hull d n := fun _ hf => Poly.in_hull hf
  let : FiniteDimensional ℝ (hull d n) :=
    (Submodule.fg_iff_finiteDimensional _).mp (hull_fg d n)
  exact FiniteDimensional.of_injective (Submodule.inclusion hi)
    (Submodule.inclusion_injective hi)

#print axioms trial_finite

end Dual

end
end Landau.Sharp
