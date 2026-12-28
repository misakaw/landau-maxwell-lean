module
public import Sharp.Poly28Integrated
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

def off (i j : Fin d) : ℝ := if i=j then 0 else 1

def star (k i j : Fin d) : ℝ := if i=k ∨ j=k then off i j else 0

theorem star_diag (k i : Fin d) : star k i i = 0 := by simp [star,off]
theorem star_symm (k i j : Fin d) : star k i j = star k j i := by
  unfold star off
  simp only [or_comm,eq_comm]

theorem off_diag (i : Fin d) : off i i = 0 := by simp [off]
theorem off_symm (i j : Fin d) : off i j = off j i := by simp only [off,eq_comm]

theorem off_sum (i : Fin d) (v : Space d) :
    (∑ j, off i j * v j) = others v i := by
  have he (j : Fin d) : off i j * v j = v j - (if i=j then v j else 0) := by
    unfold off
    split <;> ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,others]

theorem off_count (i : Fin d) : (∑ j, off i j) = order d := by
  simpa only [mul_one,others,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,order] using off_sum i (fun _ => 1)

theorem part_off (hd : 2 ≤ d) (M : Space d) (hf : ContDiff ℝ ∞ f) :
    part off M f = Velocity.backward M f := by
  have he (i : Fin d) : drift off i = 2 := by
    have hq := order_pos hd
    rw [drift,off_count]
    field_simp
    ring
  have hz (i j : Fin d) (x : Space d) : off i j * rot i j (D j f) x =
      rot i j (D j f) x := by
    by_cases h : i=j
    · subst j; simp [rot]
    simp [off,h]
  funext x
  rw [backward_split hd M hf]
  simp only [part,he,hz,radialSpin,Velocity.euler,Finset.sum_sub_distrib,
    Finset.mul_sum,mul_assoc]
  ring

theorem matches_off (hd : 2 ≤ d) (M : Space d)
    (hi : ∀ {n} {f : Scalar d}, Poly n f → Integrable f μ) : Matches off M μ := by
  intro n f hf
  rw [part_off hd M hf.smooth]
  exact ⟨hi (hf.backward M),rfl⟩

#print axioms matches_off

end Dual

end
end Landau.Sharp
