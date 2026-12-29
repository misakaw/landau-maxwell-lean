module
public import Sharp.SplitHeat29BandTray
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Band
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreBand
def mix (t a b : ℝ) := (1-t)*a+t*b

def Flat (f : ℝ → ℝ) : Prop :=
  ∀ t a b, f (mix t a b) = mix t (f a) (f b)

variable {t a b x y : ℝ}

theorem mix_one (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < mix t a b := by
  have u := sub_nonneg.mpr ht.2
  have v := ht.1
  unfold mix
  rcases v.eq_or_lt with hv|hv
  · rw [← hv]; simpa using ha
  exact add_pos_of_nonneg_of_pos (mul_nonneg u ha.le) (mul_pos hv hb)

theorem mix_le (ht : t ∈ Icc (0:ℝ) 1) (ha : a ≤ x) (hb : b ≤ x) :
    mix t a b ≤ x := by
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hb ht.1]

theorem mix_sq (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    (mix t x y)^2 / mix t a b ≤ mix t (x^2/a) (y^2/b) := by
  rw [div_le_iff₀ (mix_one ht ha hb)]
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ht.1) (sq_nonneg (a*y-b*x))
  unfold mix
  field_simp
  linarith only [h]

theorem split (hx : x ∈ Icc a b) (hab : a < b) :
    ∃ t ∈ Icc (0:ℝ) 1, x = mix t a b := by
  have h := sub_pos.mpr hab
  refine ⟨(x-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr hx.1) h.le,
    (div_le_one h).mpr (by linarith only [hx.2])⟩,?_⟩
  unfold mix
  field_simp
  ring

theorem Flat.square {f g : ℝ → ℝ} (hf : Flat f) (hg : Flat g)
    (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < g a) (hb : 0 < g b) :
    (f (mix t a b))^2/g (mix t a b) ≤ mix t ((f a)^2/g a) ((f b)^2/g b) := by
  rw [hf,hg]
  exact mix_sq ht ha hb _ _

end Band

end SplitHeat
end Dual
end
end Landau.Sharp
