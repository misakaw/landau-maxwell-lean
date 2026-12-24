module

public import Landau.AtomicLimits

@[expose] public section

/-! Two equally weighted beams at ±√d eᵢ. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

namespace Beams
variable (i : Fin d)

def tip (i : Fin d) := Real.sqrt (d:ℝ) • e i

theorem tip_sq : r2 (tip i) = d := by
  have he : r2 (e i) = 1 := by rw [← vdot_self,vdot_basis]; simp [e]
  rw [tip,r2_smul,Real.sq_sqrt (Nat.cast_nonneg _),he,mul_one]

theorem tip_ne : -tip i ≠ tip i := by
  intro he
  have h : 0 < (d:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hp := Real.sqrt_pos.mpr h
  have hh := congrFun he i
  simp only [Pi.neg_apply,tip,Pi.smul_apply,smul_eq_mul,e,ite_true,mul_one] at hh
  linarith

def pair (i : Fin d) : Cloud Bool d where
  z := fun b => if b then tip i else -tip i
  p := fun _ => 1/2
  distinct := by
    intro x y h
    cases x <;> cases y <;> simp_all [tip_ne i,(tip_ne i).symm]
  positive := fun _ => by norm_num
  total := by norm_num

theorem integral_pair (φ : Space d → ℝ) :
    (∫ x, φ x ∂(pair i).start) = 1/2 * φ (tip i) + 1/2 * φ (-tip i) := by
  rw [(pair i).integral_start]
  simp [pair]

theorem normalized : Normalized (pair i).start := by
  refine ⟨(pair i).start_second,inferInstance,?_,?_⟩
  · intro j
    rw [firstMoment,integral_pair,Pi.neg_apply]
    ring
  have he (x : Space d) : r2 (-x) = r2 x := by simp [r2]
  rw [integral_pair,he,tip_sq]
  ring

theorem standard : Standard (pair i).start := by
  have hn := normalized i
  refine ⟨hn.toSecondMoments,hn.prob,hn.centered,?_,hn.trace⟩
  intro j k hjk
  rw [rawMoment,integral_pair]
  by_cases hij : i = j
  · subst j
    simp [tip,e,hjk]
  simp [tip,e,hij]

theorem exceptional (hd : 2 ≤ d) : (pair i).exponent = (d:ℝ)+1 := by
  have hd' : diagonal (pair i).start i = d := by
    rw [diagonal,rawMoment,integral_pair]
    simp only [Pi.neg_apply,neg_mul_neg,tip,Pi.smul_apply,smul_eq_mul,e,ite_true,mul_one,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    ring
  have hz : diffusivity (pair i).start i = 0 := by rw [diffusivity,hd',sub_self,zero_div]
  rw [← Cloud.dimension_eq (standard i) hd,dimension,ite_eq_left (show ∃ j,
    diffusivity (pair i).start j = 0 from ⟨i,hz⟩)]

end Beams

end
end Landau.Velocity.Atom
