module

public import NewBounds.Physical
public import NewBounds.Planar.Regular

@[expose] public section

namespace Landau.Velocity.Improved
open MeasureTheory Landau.High
noncomputable section
set_option autoImplicit false

variable {d : ℕ}

/-- A common denominator for all entropy production values, including infinity. -/
def bound (d : ℕ) : ℝ := if d = 2 then 6912/31 else Better.denominator d

theorem positive (hd : 2 ≤ d) : 0 < bound d := by
  rcases hd.eq_or_lt with h|h
  · subst d
    norm_num [bound]
  rw [bound,ite_eq_right (by omega : d ≠ 2)]
  exact Better.positive (by omega)

theorem strengthened (hd : 2 ≤ d) {u : Space d → ℝ}
    [IsProbabilityMeasure (law u)] (h : Regular u) (ht : ∑ i, temp u i = (d:ℝ)) :
    phi u (diffusion u) (order d) + 2 * production u (diffusion u) (order d) +
      2*(production u (diffusion u) (order d))^2/bound d ≤
      -(hotMass (diffusion u)/(1-hotMass (diffusion u)))^2/128 := by
  rcases hd.eq_or_lt with e|e
  · subst d
    rw [Nat.cast_ofNat] at ht
    have r := h.enhanced_planar_static ht planar_spectral_estimate
    rw [bound,ite_eq_left rfl]
    linarith only [r]
  rw [bound,ite_eq_right (by omega : d ≠ 2)]
  exact Better.static_rho (by omega) h ht

theorem uniform (hd : 2 ≤ d) : Static d (bound d) := by
  intro u hu h ht
  exact (strengthened hd h ht).trans
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))

theorem range (hd : 2 ≤ d) : (d:ℝ)+1 ≤ bound d ∧ bound d < 128*(d:ℝ) := by
  refine ⟨necessary hd (uniform hd) (positive hd),?_⟩
  rcases hd.eq_or_lt with h|h
  · subst d
    norm_num [bound]
  rw [bound,ite_eq_right (by omega : d ≠ 2)]
  exact Better.improvement (by omega)

theorem all_times (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) :
    scaledSupremum d t ≤ bound d := upper (uniform hd) (positive hd) ht

end
end Landau.Velocity.Improved

namespace Landau.Paper
open MeasureTheory Velocity.Improved
open scoped ENNReal
noncomputable section
set_option autoImplicit false

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ : V d → ℝ} {m s t : ℝ}

/-- The strengthened time-zero estimate with mass, time and the
extended production in precisely the variables of Paper.comparison. -/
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
end Landau.Paper
