module
public import Sharp.ShiftMean28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {g l : Ω → ℝ} {f : Ω → Jet} {P R q : ℝ}

theorem Radius.capped (h : Radius ρ g l P R) (hm : Jet.Meas f)
    (hu : ∀ w, Minor (f w) (g w) (l w)) : Jet.Capped (Jet.mean ρ f) P R := by
  have a := (h.estimate (k := 1) (by decide) (show (0:ℝ) ≤ 4 by norm_num)
    hm.val.aestronglyMeasurable (fun w => (hu w).val)).2
  have b := (h.estimate (k := 3) (by decide) (show (0:ℝ) ≤ 4 by norm_num)
    hm.first.aestronglyMeasurable (fun w => (hu w).first)).2
  have c := (h.estimate (k := 5) (by decide) (show (0:ℝ) ≤ 4 by norm_num)
    hm.second.aestronglyMeasurable (fun w => (hu w).second)).2
  exact ⟨a.trans_eq (by ring), b.trans_eq (by ring), c.trans_eq (by ring)⟩

theorem Radius.denom (h : Radius ρ g l P R) (hm : Jet.Meas f)
    (hv : ∀ w, (f w).val = g w)
    (h₁ : ∀ w, |(f w).first| ≤ 1 * (g w * (l w)^2))
    (h₂ : ∀ w, |(f w).second| ≤ 1 * (g w * (l w)^4)) :
    Jet.Denom (Jet.mean ρ f) R := by
  have a := (h.estimate (by decide) zero_le_one hm.first.aestronglyMeasurable h₁).2
  have b := (h.estimate (by decide) zero_le_one hm.second.aestronglyMeasurable h₂).2
  have he : (Jet.mean ρ f).val = P := by
    change (∫ w, (f w).val ∂ρ) = P
    simp only [hv,h.base.value]
  refine ⟨he.symm ▸ h.pos,h.one,a.trans_eq (by rw [he]; ring),b.trans ?_⟩
  rw [he]
  nlinarith only [mul_nonneg h.pos.le (pow_nonneg (zero_le_one.trans h.one) 4)]

theorem pair_under {u v p : Jet} (hp : Jet.Denom p R)
    (hu : Jet.Capped u p.val R) (hv : Jet.Capped v p.val R) :
    Jet.Under (u.pair v p) (1536 * (p.val * R^6)) := by
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp.radius
    (show 2 ≤ 6 by decide)) hp.pos.le
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp.radius
    (show 4 ≤ 6 by decide)) hp.pos.le
  have h₆ := mul_nonneg hp.pos.le (pow_nonneg (zero_le_one.trans hp.radius) 6)
  refine ⟨(Jet.pair_val hp hu hv).trans ?_,(Jet.pair_first hp hu hv).trans ?_,
    (Jet.pair_second hp hu hv).trans_eq (by ring)⟩
  · linarith only [h₂,h₆]
  · linarith only [h₄,h₆]

def sixthK (q : ℝ) (n v : Space d) := weightK q n * size n v ^ 6

theorem Minor.under {u : Jet} {G L : ℝ} (h : Minor u G L) (hg : 0 ≤ G) (hl : 1 ≤ L) :
    Jet.Under u (4 * (G * L^6)) := by
  have hb (k : ℕ) (hk : k ≤ 6) : 4 * (G * L^k) ≤ 4 * (G * L^6) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl hk) hg)
      (by norm_num)
  exact ⟨h.val.trans (hb _ (by decide)),h.first.trans (hb _ (by decide)),
    h.second.trans (hb _ (by decide))⟩

theorem density_under (hq : 0 < q) (n v : Space d) :
    Jet.Under (densityJet q n v) (4*sixthK q n v) := by
  have hg := (weight_pos n hq).le
  have hl := size_ge n v
  have hb (k : ℕ) (hk : k ≤ 6) : 1 * (weightK q n * size n v^k) ≤ 4*sixthK q n v :=
    mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl hk) hg)
      (mul_nonneg hg (pow_nonneg (zero_le_one.trans hl) _)) (by norm_num)
  refine ⟨?_,(density_minor n v hq).1.trans (hb _ (by decide)),
    (density_minor n v hq).2.trans (hb _ (by decide))⟩
  simpa only [densityJet,abs_of_nonneg hg,one_mul,pow_zero,mul_one] using
    (show |weightK q n| ≤ 4*sixthK q n v by
      simpa only [abs_of_nonneg hg,one_mul,pow_zero,mul_one] using hb 0 (by decide))

#print axioms pair_under

end Shift

end
end Landau.Sharp
