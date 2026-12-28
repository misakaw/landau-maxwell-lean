module
public import Sharp.AlignCost28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Align

open Landau.Dynamics Landau.Velocity.Atom

variable {P : Space d ≃L[ℝ] Space d} {j : Fin d} {x y w : Space d} {c z u v : ℝ}

variable {K : ℝ} {M : ℝ → Fin d → ℝ} (hM : ∀ i, Continuous (fun u => M u i))

def discrepancy (P : Space d ≃L[ℝ] Space d)
    (M : ℝ → Fin d → ℝ) (hM : ∀ i, Continuous (fun u => M u i))
    (δ t : ℝ) (x y : Space d) (a : Event d) :=
  r2 (P ((maxwellSystem M hM).jump δ t a x) - (system P M hM).jump δ t a y)

theorem difference (P : Space d ≃L[ℝ] Space d)
    (δ t : ℝ) (x y : Space d) (a : Event d) :
    P ((maxwellSystem M hM).jump δ t a x) - (system P M hM).jump δ t a y =
      Walk.move δ (P x-y) ((-2:ℝ) • (P x-y)) (gap P M t x y a.1) a.2 := by
  rcases a with ⟨i,b⟩
  cases b <;> simp only [System.jump,maxwellSystem,system,Walk.move,Bool.false_eq_true,
    ite_true,ite_false,map_add,map_sub,map_smul,gap,smul_sub] <;> abel

theorem error_step (hp : Orthogonal P) (hd : 2 ≤ d) (hm : Allowed (M t))
    (hb : ∀ i, r2 (P (e i)-e i) ≤ K)
    (hδ : 0 ≤ s) (hδ' : s ≤ 1/2) (x y : Space d) :
    uniform (discrepancy P M hM s t x y) ≤ r2 (P x-y) + 2*s*d*K := by
  let D := P x-y
  have hG : (∑ i, M t i * r2 (P (e i)-e i)) ≤ (d:ℝ) * K := by
    rw [← hm.trace,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hm.nonneg i)
  have hD : (1-2*s)^2+2*s ≤ 1 := by nlinarith
  have : NeZero d := ⟨by omega⟩
  rw [uniform_pair]
  simp only [discrepancy,difference,move_cost _ _ _ hδ]
  rw [uniform_add,uniform_const,uniform_mul,gap_total hd hp hm]
  rw [show P x-y + s • ((-2:ℝ) • (P x-y)) = (1-2*s) • D by dsimp [D]; module,r2_smul]
  have he := mul_le_mul_of_nonneg_right hD (r2_nonneg D)
  dsimp [D] at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left hG hδ]

#print axioms error_step

end Align

end
end Landau.Sharp
