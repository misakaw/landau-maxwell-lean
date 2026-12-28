module
public import Sharp.SmallSelection28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tube

open Landau.Dynamics Landau.Velocity.Atom

variable {f : ℝ → Space d → ℝ} {C δ : ℝ} {i : Fin d}

/-- An orthogonal choice of principal axes with one initial diffusivity at
most b. The trace convention is d, so this is a variance at least d-(d-1)b. -/
def Near (μ : Measure (Space d)) (b : ℝ) : Prop :=
  ∃ P : Similarity d, P.offset = 0 ∧ P.factor = 1 ∧ Standard (P.image 1 μ) ∧
    ∃ i, diffusivity (P.image 1 μ) i ≤ b

def restrictedD (d : ℕ) (b t : ℝ) : ℝ≥0∞ :=
  ⨆ (f : ℝ → Space d → ℝ) (_ : JQHL.SmoothInitial f)
    (_ : Near (densityMeasure (f 0)) b), closedD (f t)

def scaled (d : ℕ) (b t : ℝ) : ℝ :=
  (Real.exp (2*t)-1)*(restrictedD d b t).toReal

theorem near_iff (hd : 2 ≤ d) :
    Near μ b ↔ ∃ P : Similarity d, P.offset = 0 ∧ P.factor = 1 ∧ Standard (P.image 1 μ) ∧
      ∃ i, (d:ℝ)-order d*b ≤ diagonal (P.image 1 μ) i := by
  simp only [Near,diffusivity,div_le_iff₀ (order_pos hd),mul_comm b,
    sub_le_comm (a := (d:ℝ))]

theorem near_self (hs : Standard μ) (hi : diffusivity μ i ≤ b) : Near μ b := by
  let P : Similarity d := ⟨ContinuousLinearEquiv.refl ℝ _,0,1,zero_lt_one,
    fun x y => by simp⟩
  have hp : P.act = id := by
    funext x
    simp [Similarity.act,P]
  have he : P.image 1 μ = μ := by simp [Similarity.image,hp]
  exact ⟨P,rfl,rfl,he.symm ▸ hs,i,by rw [he]; exact hi⟩

theorem restricted_le (d : ℕ) (b t : ℝ) : restrictedD d b t ≤ JQHL.supremum d t :=
  iSup_le fun f => iSup_le fun hf => iSup_le fun _ =>
    le_iSup_of_le f (le_iSup_of_le hf le_rfl)

theorem restricted_finite (hd : 2 ≤ d) (ht : 0 < t) (b : ℝ) :
    restrictedD d b t ≠ ⊤ :=
  ne_top_of_le_ne_top (fixed_time_bounds (static_estimate hd) hd ht).1
    (restricted_le d b t)

theorem scaled_le (hd : 2 ≤ d) (ht : 0 < t) (b : ℝ) :
    scaled d b t ≤ scaledSupremum d t := by
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
    (fixed_time_bounds (static_estimate hd) hd ht).1 (restricted_le d b t))
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))

#print axioms near_iff
#print axioms near_self
#print axioms scaled_le

end Tube

end
end Landau.Sharp
