module
public import Sharp.ChordMean
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

/-- The energy of the Cartesian input tested against a covector, with
the angular directions held fixed. This expression is linear in M. -/
def input (M : Space d) (h : ℝ) (a : Event d) (p : Space d) : ℝ :=
  match a.1 with
  | .inl i => 2*count d*h*M i*(p i)^2
  | .inr _ => 0

def energyOf (M : ℝ → Space d) (h : ℝ) : History d → Space d → ℝ
  | [],_ => 0
  | a::w,p => energyOf M h w (dual h a p) + input (M (w.length*h)) h a p

variable {M N : ℝ → Space d}

theorem input_formula {m : Space d} (hm : ∀ i, 0 ≤ m i) (hh : 0 ≤ h)
    (a : Event d) (p : Space d) :
    input m h a p = pairV p (shift m h a)^2 := by
  have := count_nonneg d
  rcases a with ⟨i|⟨i,j⟩,b⟩
  · simp only [input,shift,pair_smul,pair_basis,mul_pow,
      Real.sq_sqrt hh,Real.sq_sqrt (hm i),Real.sq_sqrt (show 0 ≤ 2*count d by positivity)]
    ring
  simp [input,shift,pairV]

theorem input_bound {m : Space d} (hm : ∀ i, 0 ≤ m i) (hu : ∀ i, m i ≤ 2)
    (hh : 0 ≤ h) (a : Event d) (p : Space d) :
    0 ≤ input m h a p ∧ input m h a p ≤ (4*count d)*h*r2 p := by
  have := count_nonneg d
  rcases a with ⟨i|⟨i,j⟩,b⟩
  · simp only [input]
    have := hm i
    refine ⟨by positivity,?_⟩
    have hb := mul_le_mul (hu i) (coord_sq p i) (sq_nonneg _) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*count d*h by positivity)]
  exact ⟨le_rfl,mul_nonneg (by positivity) (r2_nonneg p)⟩

theorem energy_add (M N : ℝ → Space d) (h : ℝ) (w : History d) (p : Space d) :
    energyOf (M+N) h w p = energyOf M h w p + energyOf N h w p := by
  induction w generalizing p with
  | nil => simp [energyOf]
  | cons a w ih =>
    rw [energyOf,energyOf,energyOf,ih]
    rcases a with ⟨i|⟨i,j⟩,b⟩ <;> simp only [input,Pi.add_apply] <;> ring

theorem energy_sub (M N : ℝ → Space d) (h : ℝ) (w : History d) (p : Space d) :
    energyOf (M-N) h w p = energyOf M h w p - energyOf N h w p := by
  simpa only [sub_add_cancel] using (eq_sub_iff_add_eq.mpr
    (show energyOf (M-N) h w p + energyOf N h w p = energyOf ((M-N)+N) h w p by
      rw [energy_add]) : energyOf (M-N) h w p = energyOf ((M-N)+N) h w p - energyOf N h w p)

theorem energy_mono (hh : 0 ≤ h) (hn : ∀ t, 0 ≤ t → ∀ i, M t i ≤ N t i)
    (w : History d) (p : Space d) : energyOf M h w p ≤ energyOf N h w p := by
  have := count_nonneg d
  induction w generalizing p with
  | nil => exact le_rfl
  | cons a w ih =>
    rw [energyOf,energyOf]
    refine add_le_add (ih _) ?_
    rcases a with ⟨i|⟨i,j⟩,b⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hn (w.length*h) (by positivity) i) (by positivity)) (sq_nonneg _)
    exact le_rfl

#print axioms energy_mono

end Chord

end
end Landau.Sharp
