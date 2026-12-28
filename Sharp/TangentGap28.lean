module
public import Sharp.TangentDensity28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


theorem side_r2 (j : Fin (q+1)) (v : Space (q+1)) :
    r2 v = (v j)^2 + r2 (side j v) :=
  Fin.sum_univ_succAbove (fun i => (v i)^2) j

theorem offset_radius (hq : 0 < q) (j : Fin (q+1)) (v : Space (q+1)) :
    r2 (offset j v) ≤ r2 v / base q := by
  have hw := width_pos hq (v j)
  have hb := base_pos hq
  have he : r2 (offset j v) = r2 (side j v) / width q (v j) := by
    simp only [r2,offset,div_pow,Real.sq_sqrt hw.le,Finset.sum_div]
  rw [he,side_r2 j v]
  have hm : base q ≤ width q (v j) := le_add_of_nonneg_right (by positivity)
  have hs : 0 ≤ r2 (side j v) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact (div_le_div_of_nonneg_left hs hb hm).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) hb.le)

theorem logarithmic_gap {x C M : ℝ} (hx : 0 ≤ x) (hm : x ≤ M)
    (hC : 0 < C) (hθ : θ ∈ Ioo (0:ℝ) 1) :
    Real.log (x+C) - Real.log (x+C/θ) ≤ -(C/(M+C))*(1-θ) := by
  have ht := hθ.1
  have hp := hx.trans hm
  have hθ' : 0 ≤ 1-θ := sub_nonneg.mpr hθ.2.le
  have hd : θ*x+C ≤ M+C :=
    add_le_add_left ((mul_le_of_le_one_left hx hθ.2.le).trans hm) _
  rw [← Real.log_div (by positivity) (by positivity)]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  have he : (x+C)/(x+C/θ)-1 = -(C/(θ*x+C))*(1-θ) := by
    field_simp
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (neg_le_neg (div_le_div_of_nonneg_left hC.le (by positivity) hd)) hθ'

theorem finite_gap (hq : 0 < q) (hc : 0 < c) (M : ℝ) :
    ∃ β : ℝ, 0 < β ∧ ∀ θ ∈ Ioo (0:ℝ) 1, ∀ j : Fin (q+1), ∀ v : Space (q+1), r2 v ≤ M →
      Real.log ((floorVar q c:ℝ)+q+r2 (offset j v)) -
        Real.log ((floorVar q (c/θ):ℝ)+q+r2 (offset j v)) ≤ -β*(1-θ) := by
  have hb := base_pos hq
  let C := q*c/base q
  let N := 3*q + max M 0 / base q
  have hC : 0 < C := by unfold C; positivity
  have hN : 0 < N := by unfold N; positivity
  refine ⟨C/(N+C),by positivity,?_⟩
  intro θ hθ j v hv
  have ht := hθ.1
  let x := 3*q + r2 (offset j v)
  have hs : 0 ≤ r2 (offset j v) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hx : 0 ≤ x := by unfold x; positivity
  have hm : x ≤ N := add_le_add_right ((offset_radius hq j v).trans
    (div_le_div_of_nonneg_right (hv.trans (le_max_left M 0)) hb.le)) _
  rw [floorVar_val hq hc.le,floorVar_val hq (by positivity)]
  have h₁ : (2*(q:ℝ)+q*c/base q)+q+r2 (offset j v) = x+C := by unfold x C; ring
  have h₂ : (2*(q:ℝ)+q*(c/θ)/base q)+q+r2 (offset j v) = x+C/θ := by unfold x C; ring
  rw [h₁,h₂]
  exact logarithmic_gap hx hm hC hθ

end Tangent

end
end Landau.Sharp
