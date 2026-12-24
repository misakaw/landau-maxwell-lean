import Landau.Paper
import NewBounds.AllMass
import NewBounds.EscapeResult
import NewBounds.SharpGap

/-!
两页简报的核验入口。前两个证明沿用 Landau.Paper.no_wait 与
Landau.Paper.improved_comparison 的证明步骤，放入独立命名空间。
文中用 D 表示闭熵产生率。质量为 m 时，scaled m 表示 D / m²。
-/

namespace Landau.Paper.Brief

open MeasureTheory Velocity.Improved
open scoped ENNReal
noncomputable section
set_option autoImplicit false

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ : V d → ℝ} {m s t : ℝ}

-- 1. 允许 s = 0。初始熵产生率可以为无穷大。
theorem no_wait (hd : 2 ≤ d) (h : Solution f f₀) (hm : 0 < m)
    (hmass : (∫ v, f₀ v) = m) (hs : 0 ≤ s) (hst : s ≤ t) :
    production (f t) ≤
      ENNReal.ofReal (Real.exp (-2*m*(t-s))) * production (f s) := by
  rw [production_eq (h.slices _ (hs.trans hst)),
      production_eq (h.slices _ hs)]
  exact (((solution_iff hd).mp h).landau_maxwell hm hmass).1 s t hs hst

-- 2. 在 s < t 时给出有限上界。⊤ 表示正无穷。
theorem improved_comparison (hd : 2 ≤ d) (h : Solution f f₀) (hm : 0 < m)
    (hmass : (∫ v, f₀ v) = m) (hs : 0 ≤ s) (hst : s < t) :
    let y := scaled m (f s)
    let factor := Real.exp (-2*m*(t-s))
    let cap := ENNReal.ofReal (bound d/(Real.exp (2*m*(t-s))-1))
    let rhs := if y = ⊤ then cap else
      ENNReal.ofReal (factor*y.toReal / (1+(1-factor)*y.toReal/bound d))
    scaled m (f t) ≤ rhs ∧ rhs ≤ cap :=
  with_constant hd (positive hd) (uniform hd) h hm hmass hs hst

end
end Landau.Paper.Brief

namespace Landau.Velocity.Brief

open scoped ENNReal

-- 3. 归一化初值。径向上确界严格小于一般上确界。
theorem radial_gap {d : ℕ} {t : ℝ} (hd : 2 ≤ d) (ht : 0 < t) :
    Round.constrained d t ⊤ = ENNReal.ofReal (d / (Real.exp (2*t)-1)) ∧
    Round.constrained d t ⊤ < JQHL.supremum d t := by
  constructor
  · rw [Round.optimal hd ht, Dynamics.extendedDecayProfile_top ht, Dynamics.decayCap]
  · obtain ⟨_, f, hf, _, _, hr, hu, _⟩ := Escape.finite_separation hd ht
    exact (hr.trans hu).trans_le (le_iSup_of_le f (le_iSup_of_le hf le_rfl))

end Landau.Velocity.Brief

#print axioms Landau.Paper.Brief.no_wait
#print axioms Landau.Paper.Brief.improved_comparison
#print axioms Landau.Velocity.Brief.radial_gap
#print axioms Landau.Paper.optimal_factor
#print axioms Landau.Paper.covariance_comparison
#print axioms Landau.Velocity.Round.optimal
#print axioms Landau.Velocity.Escape.finite_separation
#print axioms Landau.Velocity.Gap.no_endpoint
