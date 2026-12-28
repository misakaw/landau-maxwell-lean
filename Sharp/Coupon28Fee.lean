module
public import Sharp.Coupon28Rate
public import Sharp.Mask28Rank
public import Sharp.Weight28Clock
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

namespace Turn

variable {p : Space d} {k : Fin d} {T : ℝ}

def supplement (μ : Measure (Space d)) (p : Space d) (i j : Fin d) :=
  2*(p j + avg p)*(diffusivity μ i-diffusivity μ j)^2 / diffusivity μ i

def provision (μ : Measure (Space d)) (p : Space d) (T : ℝ) (v : Space d)
    (i j : Fin d) (s : ℝ) :=
  evolve p T 0 i * v j + evolve p T 0 j * v i + s*supplement μ p i j

theorem evolve_upper (hd : 2 ≤ d) (hp : ∀ i, 0 < p i) (hs : s ≤ T) (j : Fin d) :
    evolve p T s j ≤ p j + avg p := by
  have ha : 0 ≤ avg p :=
    div_nonneg (Finset.sum_nonneg (fun j _ => (hp j).le)) (by positivity)
  have hq := order_pos hd
  have hu : 0 < fast d := by unfold fast; positivity
  have h₁ : Real.exp (2*(s-T)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [hs])
  have h₂ : Real.exp (fast d*(s-T)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hu.le (sub_nonpos.mpr hs))
  unfold evolve
  linarith only [mul_nonneg ha (sub_nonneg.mpr h₁),
    mul_nonneg (hp j).le (sub_nonneg.mpr h₂),mul_nonneg ha (Real.exp_pos (fast d*(s-T))).le]

theorem supplement_bound (hd : 2 ≤ d) (hs : Standard μ)
    (hp : ∀ i, 0 < p i) (ht : t ∈ Ioo 0 T) (hi : 0 < diffusivity μ i) (j : Fin d) :
    gap (track μ (star k) p T) i j t ≤ supplement μ p i j := by
  have hm := matrix_pos hd hs ht.1 i
  have hp' := evolve_upper hd hp ht.2.le j
  have ha := (evolve_pos hd hp ht.2.le j).le.trans hp'
  have hR := thermalFactor_pos d t
  have hR' := thermalFactor_le hd ht.1.le
  have he : prescribed μ t i - prescribed μ t j =
      thermalFactor d t*(diffusivity μ i-diffusivity μ j) := by unfold prescribed; ring
  have h₁ : thermalFactor d t ^ 2 * diffusivity μ i ≤ prescribed μ t i := by
    unfold prescribed
    linarith only [hR',mul_nonneg (mul_nonneg hR.le (sub_nonneg.mpr hR')) hi.le]
  have h₂ := mul_le_mul hp' h₁ (mul_nonneg (sq_nonneg _) hi.le) ha
  change evolve p T t j * (2*(prescribed μ t i-prescribed μ t j))^2/(2*prescribed μ t i) ≤ _
  rw [supplement,he,div_le_div_iff₀ (by positivity) hi]
  linear_combination 4*(diffusivity μ i-diffusivity μ j)^2*h₂

theorem cold_positive (hd : 2 ≤ d) (hs : Standard μ)
    (hk : ∀ i, Velocity.diagonal μ i ≤ Velocity.diagonal μ k) (hi : i ≠ k) :
    0 < diffusivity μ i := by
  rcases (hs.diffusivity_nonneg hd i).eq_or_lt with h|h
  · have hq := order_pos hd
    have hh : AxialData μ i := by
      rw [diffusivity,eq_div_iff hq.ne',zero_mul] at h
      exact (sub_eq_zero.mp h.symm).symm
    have h₁ := hk i
    rw [hh.cold hs (Ne.symm hi),show Velocity.diagonal μ i = (d:ℝ) from hh] at h₁
    have h₂ : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    exact absurd h₁ (not_le.mpr h₂)
  exact h

#print axioms supplement_bound
#print axioms cold_positive

end Turn

end Dual

end
end Landau.Sharp
