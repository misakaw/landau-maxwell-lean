module
public import Sharp.ChordLimit
public import Sharp.ChordScore
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

variable [NeZero d] {M : ℝ → Space d} {c l : ℝ → ℝ} {A L R : ℝ} {i : Fin d}

/-- Deterministic input for the pathwise quadratic comparison. Here
A is the integrated floor, L the integrated width, and R the mean
directional contribution of the Cartesian noise. -/
structure Band (M : ℝ → Space d) (c l : ℝ → ℝ) (t A L : ℝ)
    (i : Fin d) (R : ℝ) : Prop where
  dim : 2 ≤ d
  time : 0 < t
  minimum : 0 < A
  width : 0 < L
  lower : ∀ s, 0 ≤ s → 0 ≤ c s ∧ c s ≤ 2
  span : ∀ s, 0 ≤ s → 0 ≤ l s ∧ l s ≤ 2
  bottom : ∀ s, 0 ≤ s → ∀ j, c s ≤ M s j
  top : ∀ s, 0 ≤ s → ∀ j, M s j ≤ c s+l s
  bounded : ∀ s, 0 ≤ s → ∀ j, M s j ≤ 2
  floorLimit : Tendsto (fun n => integrated 2 c (mesh t n) (n+1)) refineNat (𝓝 A)
  spanLimit : Tendsto (fun n => integrated 2 l (mesh t n) (n+1)) refineNat (𝓝 L)
  meanLimit : Tendsto (fun n => paths d (n+1)
    (fun w => energyOf M (mesh t n) w (e i))) refineNat (𝓝 R)

theorem Band.margin_limit (h : Band M c l t A L i R)
    {P : ℕ → History d → Space d} {H : ℝ} (hP : ∀ n w j, |P n w j| ≤ H) :
    Tendsto (fun n => paths d (n+1) (fun w =>
      margin M c l A L (mesh t n) i w (P n w))) refineNat (𝓝 (cap A L (R-A))) := by
  have hQ (n w j) : |(e i-A • P n w) j| ≤ 1+|A| * H := by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · simp only [e]
      split <;> norm_num
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hP n w j) (abs_nonneg _)
  have hu := energy_limit h.dim h.time h.lower h.floorLimit hP
  have hv := energy_limit h.dim h.time h.span h.spanLimit
    (P := fun n w => e i-A • P n w) hQ
  have hx : Tendsto (fun n => paths d (n+1)
      (fun w => energyOf (scalar c) (mesh t n) w (e i))) refineNat (𝓝 A) := by
    simp only [scalar_mean h.dim (mesh_pos h.time _).le,basis_r2,mul_one]
    exact h.floorLimit
  have hh := ((((h.meanLimit.sub hx).div_const (A*(A+L))).const_sub (1/A)).sub hu).add
    (hv.div_const (A*L))
  simp only [sub_zero,zero_div,add_zero] at hh
  simp only [margin_mean,cap,excess]
  exact hh

#print axioms Band.margin_limit

end Chord

end
end Landau.Sharp
