module

public import Landau.Motion

@[expose] public section

/-! Square-integrable error bounds for the fixed-time approximations
of a solution by measurable functions of its driving Brownian paths. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → Space d}
  {a b L : ℝ}

structure SquareBound (P : Measure Ω) (X : Ω → Space d) (a : ℝ) : Prop where
  square : Square P X
  bound : (∫ w, r2 (X w) ∂P) ≤ a

theorem SquareBound.mono (h : SquareBound P X a) (hab : a ≤ b) : SquareBound P X b :=
  ⟨h.square,h.bound.trans hab⟩

theorem SquareBound.add (h : SquareBound P X a) (k : SquareBound P Y b) :
    SquareBound P (fun w => X w + Y w) (2*(a+b)) := by
  have hs := h.square.add k.square
  refine ⟨hs,(integral_mono hs.int
    ((h.square.int.add k.square.int).const_mul 2) (fun _ => r2_triangle _ _)).trans ?_⟩
  rw [integral_const_mul]
  change 2 * (∫ w, r2 (X w) + r2 (Y w) ∂P) ≤ _
  rw [integral_add h.square.int k.square.int]
  exact mul_le_mul_of_nonneg_left (add_le_add h.bound k.bound) (by norm_num)

theorem SquareBound.push (h : SquareBound P X a) (hm : Measurable Y) (hL : 0 ≤ L)
    (he : ∀ w, r2 (Y w) ≤ L * r2 (X w)) : SquareBound P Y (L*a) := by
  have hu := h.square.int.const_mul L
  have hv : Integrable (fun w => r2 (Y w)) P := by
    refine hu.mono' (smooth_r2.continuous.measurable.comp hm).aestronglyMeasurable ?_
    refine ae_of_all _ fun w => ?_
    rw [Real.norm_of_nonneg (r2_nonneg _)]
    exact he w
  refine ⟨square_of_int hm hv,(integral_mono hv hu he).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.bound hL

theorem SquareBound.smul (h : SquareBound P X a) (c : ℝ) :
    SquareBound P (fun w => c • X w) (c^2*a) := by
  refine ⟨h.square.smul c,?_⟩
  simp only [r2_smul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.bound (sq_nonneg _)

theorem SquareBound.drag (h : SquareBound P (fun w => X w - Y w) a) :
    SquareBound P (fun w => drag (X w) - drag (Y w)) (4*a) := by
  have hu := h.smul (-2)
  simpa only [Walk.drag,smul_sub,show (-2:ℝ)^2 = 4 by norm_num] using hu

def spinCost (d : ℕ) := (Real.sqrt (2/order d))^2 * 4

theorem spinCost_nonneg (d : ℕ) : 0 ≤ spinCost d := by unfold spinCost; positivity

theorem physical_lipschitz (μ : Measure (Space d)) (i : Axis d) (t : ℝ)
    (x y : Space d) : r2 (physicalK μ i t x - physicalK μ i t y) ≤ spinCost d * r2 (x-y) := by
  cases i with
  | inl i =>
    simp only [physicalK,fields,sub_self]
    exact le_trans (by simp [r2] : r2 (0:Space d) ≤ 0)
      (mul_nonneg (spinCost_nonneg d) (r2_nonneg _))
  | inr p =>
    have he : spinVec p.1.1 p.1.2 x - spinVec p.1.1 p.1.2 y =
        spinVec p.1.1 p.1.2 (x-y) := by
      simp only [spinVec,Pi.sub_apply,sub_smul]
      abel
    rw [physicalK,fields,fields,← smul_sub,he,r2_smul,spinCost,mul_assoc]
    exact mul_le_mul_of_nonneg_left (spinVec_bound _ _ _) (sq_nonneg _)

theorem SquareBound.noise [NeZero d] (h : SquareBound P (fun w => X w - Y w) a)
    (hx : Measurable X) (hy : Measurable Y) (μ : Measure (Space d)) (i : Axis d) (t : ℝ) :
    SquareBound P (fun w => physicalK μ i t (X w) - physicalK μ i t (Y w)) (spinCost d*a) := by
  have hK := ((physical_rep μ).cont i t).measurable
  exact h.push ((hK.comp hx).sub (hK.comp hy)) (spinCost_nonneg d)
    (fun _ => physical_lipschitz μ i t _ _)

end
end Landau.Velocity.Walk
