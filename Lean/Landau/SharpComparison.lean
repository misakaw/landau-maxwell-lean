module

public import Landau.Normalization

@[expose] public section

/-!
# Consequences of the exact comparison profile in extended nonnegative reals

This includes infinite starting values, all masses, and strictness also
when the starting value is infinite.
-/

namespace Landau.Dynamics
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {C δ : ℝ}

theorem extended_cap (hC : 0 < C) (hδ : 0 < δ) (x : ℝ≥0∞) :
    extendedDecayProfile C δ x ≤ ENNReal.ofReal (C / (Real.exp (2 * δ) - 1)) := by
  by_cases hi : x = ⊤
  · rw [hi,extendedDecayProfile_top hδ]
    exact le_rfl
  rw [extendedDecayProfile,ite_eq_right (by exact fun h => (hi h).elim)]
  exact ENNReal.ofReal_le_ofReal (decayProfile_le_cap hC hδ ENNReal.toReal_nonneg)

theorem extended_strict (hC : 0 < C) (hδ : 0 < δ) {x : ℝ≥0∞} (hx : 0 < x) :
    extendedDecayProfile C δ x < ENNReal.ofReal (Real.exp (-2 * δ)) * x := by
  have hp := Real.exp_pos (-2 * δ)
  by_cases hi : x = ⊤
  · rw [hi,extendedDecayProfile_top hδ,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne']
    exact ENNReal.ofReal_lt_top
  have hr := ENNReal.toReal_pos hx.ne' hi
  rw [extendedDecayProfile,ite_eq_right (by exact fun h => (hi h).elim)]
  have he := (ENNReal.ofReal_lt_ofReal_iff (mul_pos hp hr)).mpr
    (decayProfile_lt_exponential hC hδ hr)
  rwa [ENNReal.ofReal_mul hp.le,ENNReal.ofReal_toReal hi] at he

theorem extended_exponential (hC : 0 < C) (hδ : 0 ≤ δ) (x : ℝ≥0∞) :
    extendedDecayProfile C δ x ≤ ENNReal.ofReal (Real.exp (-2 * δ)) * x := by
  rcases hδ.eq_or_lt with he|hp
  · subst δ
    simp [Velocity.extended_zero]
  rcases eq_or_ne x 0 with he|hx
  · subst x
    simp [extendedDecayProfile,decayProfile]
  exact (extended_strict hC hp (pos_iff_ne_zero.mpr hx)).le

end
end Landau.Dynamics

namespace Landau.Velocity
open MeasureTheory Dynamics
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {f : ℝ → Space d → ℝ} {a b : ℝ}

def perMass (m : ℝ) (ρ : Space d → ℝ) : ℝ≥0∞ :=
  closedD ρ / (ENNReal.ofReal m)^2

def RationalEstimate (f : ℝ → Space d → ℝ) : Prop :=
  ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
  perMass (initialMass f) (f b) ≤ extendedDecayProfile
    (128*(d:ℝ)) (initialMass f*(b-a)) (perMass (initialMass f) (f a))

theorem perMass_eq (m : ℝ) (hm : 0 < m) (ρ : Space d → ℝ) :
    perMass m ρ = (ENNReal.ofReal m⁻¹)^2 * closedD ρ := by
  rw [perMass,ENNReal.div_eq_inv_mul,ENNReal.inv_pow,ENNReal.ofReal_inv_of_pos hm]

theorem DensitySolution.C_pos (h : DensitySolution f) : 0 < 128*(d:ℝ) := by
  have hd := h.weakEq.dim
  have : 0 < d := by omega
  positivity

theorem DensitySolution.rational_from_normal (h : DensitySolution f)
    (hn : ∀ g : ℝ → Space d → ℝ, DensitySolution g → Standard (densityPath g 0) →
      ∀ {a b : ℝ}, 0 ≤ a → a < b →
        closedD (g b) ≤ extendedDecayProfile (128*(d:ℝ)) (b-a) (closedD (g a))) :
    RationalEstimate f := by
  intro a b ha hab
  rcases hab.eq_or_lt with he|hp
  · subst b
    rw [sub_self,mul_zero,extended_zero]
  obtain ⟨P,hP,h₀⟩ := h.normalize
  have hm : 0 < initialMass f := h.positive
  have he := hn _ hP h₀ (mul_nonneg hm.le ha) (mul_lt_mul_of_pos_left hp hm)
  rw [h.at_scaled_time P ha,h.at_scaled_time P (ha.trans hp.le),← mul_sub] at he
  rw [perMass_eq _ hm,perMass_eq _ hm]
  exact he

theorem RationalEstimate.exponential (h : RationalEstimate f) (hf : DensitySolution f)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    closedD (f b) ≤ ENNReal.ofReal (Real.exp (-2 * initialMass f * (b-a))) * closedD (f a) := by
  have hm : 0 < initialMass f := hf.positive
  have he := (h ha hab).trans (extended_exponential hf.C_pos
    (mul_nonneg hm.le (sub_nonneg.mpr hab)) _)
  rw [perMass_eq _ hm,perMass_eq _ hm,mul_left_comm (ENNReal.ofReal _),← mul_assoc (-2:ℝ)] at he
  exact (ENNReal.mul_le_mul_iff_right
    (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr (inv_pos.mpr hm)).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mp he

theorem RationalEstimate.strict (h : RationalEstimate f) (hf : DensitySolution f)
    (ha : 0 ≤ a) (hab : a < b) (hp : 0 < closedD (f a)) :
    closedD (f b) < ENNReal.ofReal (Real.exp (-2 * initialMass f * (b-a))) * closedD (f a) := by
  have hm : 0 < initialMass f := hf.positive
  have hz := pow_ne_zero 2 (ENNReal.ofReal_pos.mpr (inv_pos.mpr hm)).ne'
  have hs : 0 < perMass (initialMass f) (f a) := by
    rw [perMass_eq _ hm]
    exact ENNReal.mul_pos hz hp.ne'
  have he := (h ha hab.le).trans_lt
    (extended_strict hf.C_pos (mul_pos hm (sub_pos.mpr hab)) hs)
  rw [perMass_eq _ hm,perMass_eq _ hm,mul_left_comm (ENNReal.ofReal _),← mul_assoc (-2:ℝ)] at he
  exact (ENNReal.mul_lt_mul_iff_right hz (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mp he

theorem RationalEstimate.cap (h : RationalEstimate f) (hf : DensitySolution f)
    (ha : 0 ≤ a) (hab : a < b) :
    perMass (initialMass f) (f b) ≤ ENNReal.ofReal
      (128*d / (Real.exp (2 * initialMass f * (b-a)) - 1)) := by
  rw [mul_assoc]
  exact (h ha hab.le).trans (extended_cap hf.C_pos (mul_pos hf.positive (sub_pos.mpr hab)) _)

theorem RationalEstimate.finite (h : RationalEstimate f) (hf : DensitySolution f)
    (hb : 0 < b) : closedD (f b) ≠ ⊤ := by
  have he := (h.cap hf le_rfl hb).trans_lt ENNReal.ofReal_lt_top
  intro hi
  have hm : 0 < initialMass f := hf.positive
  rw [perMass_eq _ hm,hi,ENNReal.mul_top
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (inv_pos.mpr hm)).ne')] at he
  exact (lt_irrefl _ he)

end
end Landau.Velocity
