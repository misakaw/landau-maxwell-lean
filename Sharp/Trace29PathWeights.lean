module
public import Sharp.Vista29Widths

@[expose] public section
namespace Landau.Sharp.Trace29

open Set
open scoped BigOperators
noncomputable section

/-- Endpoint-damped heat contribution of one partition interval. -/
def pathHeatStep (t : ℝ) (τ : ℕ → ℝ) (i : ℕ) : ℝ :=
  Real.exp (-2 * (t - τ (i+1))) - Real.exp (-2 * (t - τ i))

/-- Endpoint-damped rotational contribution of one partition interval. -/
def pathDriftStep (j t : ℝ) (τ : ℕ → ℝ) (i : ℕ) : ℝ :=
  (Real.exp (-2*t - (2+4*j) * τ i) -
    Real.exp (-2*t - (2+4*j) * τ (i+1))) / (1+2*j)

theorem sum_adjacent_difference (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f (i+1) - f i)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      rw [ih]
      ring

theorem pathHeat_partition {n : ℕ} {t : ℝ} (τ : ℕ → ℝ)
    (h0 : τ 0 = 0) (hn : τ n = t) :
    (∑ i ∈ Finset.range n, pathHeatStep t τ i) = scale t := by
  have h := sum_adjacent_difference
    (fun i => Real.exp (-2 * (t - τ i))) n
  rw [h0, hn] at h
  simpa [pathHeatStep, scale] using h

/-- The local heat increment, transported to the final endpoint, is the
corresponding partition weight. -/
theorem pathHeatStep_scaled_interval (T s h : ℝ) (τ : ℕ → ℝ)
    (i : ℕ) (hleft : τ i = s) (hright : τ (i+1) = s+h) :
    Real.exp (-2*(T-(s+h))) * scale h = pathHeatStep T τ i := by
  rw [pathHeatStep, hleft, hright, scale]
  rw [show -2*(T-s) = -2*(T-(s+h)) + (-2*h) by ring, Real.exp_add]
  ring

theorem pathDrift_partition {n : ℕ} {j t : ℝ} (τ : ℕ → ℝ)
    (h0 : τ 0 = 0) (hn : τ n = t) :
    (∑ i ∈ Finset.range n, pathDriftStep j t τ i) =
      (Real.exp (-2*t) - Real.exp (-(4+4*j)*t)) / (1+2*j) := by
  let F : ℕ → ℝ := fun i => Real.exp (-2*t - (2+4*j)*τ i)
  have hsum : (∑ i ∈ Finset.range n, (F i - F (i+1))) = F 0 - F n := by
    have hh := sum_adjacent_difference F n
    calc
      (∑ i ∈ Finset.range n, (F i - F (i+1))) =
          -(∑ i ∈ Finset.range n, (F (i+1) - F i)) := by
            rw [← Finset.sum_neg_distrib]
            congr 1
            ext i
            ring
      _ = -(F n - F 0) := by rw [hh]
      _ = F 0 - F n := by ring
  change (∑ i ∈ Finset.range n,
      (Real.exp (-2*t - (2+4*j)*τ i) -
        Real.exp (-2*t - (2+4*j)*τ (i+1))) / (1+2*j)) = _
  rw [← Finset.sum_div, hsum]
  simp [F, h0, hn]
  field_simp
  ring

/-- The physical rotational widths telescope to the Gaussian drift width. -/
theorem pathDrift_partition_width {d n : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (τ : ℕ → ℝ) (h0 : τ 0 = 0) (hn : τ n = t) :
    (∑ i ∈ Finset.range n,
      pathDriftStep (Dual.SplitHeat.BeamModel.beta d) t τ i) =
      Chord.driftWidth d t := by
  rw [pathDrift_partition τ h0 hn, Vista.physical_width hd t]
  simp only [Vista.damp]
  congr 1
  ring

/-- The local physical drift width, transported to the final endpoint, is
the corresponding rotational partition weight. -/
theorem pathDriftStep_scaled_interval {d : ℕ} (hd : 2 ≤ d)
    (T s h : ℝ) (τ : ℕ → ℝ) (i : ℕ)
    (hleft : τ i = s) (hright : τ (i+1) = s+h) :
    Real.exp (-2*(T-(s+h))) * Landau.Velocity.thermalFactor d s * Chord.driftWidth d h =
      pathDriftStep (Dual.SplitHeat.BeamModel.beta d) T τ i := by
  have hrate : Landau.Velocity.relaxationRate d =
      4 + 4*Dual.SplitHeat.BeamModel.beta d := by
    unfold Landau.Velocity.relaxationRate Dual.SplitHeat.BeamModel.beta Landau.Velocity.order
    have hq : (0:ℝ) < (d:ℝ)-1 := Landau.Velocity.order_pos hd
    field_simp [ne_of_gt hq]
    ring
  rw [pathDriftStep, hleft, hright, Vista.physical_width hd h]
  simp only [Vista.damp, Landau.Velocity.thermalFactor, hrate]
  rw [show -2*(T-(s+h)) = -2*T+2*s+2*h by ring]
  rw [show -(4+4*Dual.SplitHeat.BeamModel.beta d)*s = -4*s-4*Dual.SplitHeat.BeamModel.beta d*s by ring]
  rw [show -2*(2+2*Dual.SplitHeat.BeamModel.beta d)*h = -4*h-4*Dual.SplitHeat.BeamModel.beta d*h by ring]
  have hfirst :
      Real.exp (-2*T+2*s+2*h) * Real.exp (-4*s-4*Dual.SplitHeat.BeamModel.beta d*s) *
        Real.exp (-2*h) = Real.exp (-2*T-(2+4*Dual.SplitHeat.BeamModel.beta d)*s) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hsecond :
      Real.exp (-2*T+2*s+2*h) * Real.exp (-4*s-4*Dual.SplitHeat.BeamModel.beta d*s) *
        Real.exp (-4*h-4*Dual.SplitHeat.BeamModel.beta d*h) =
        Real.exp (-2*T-(2+4*Dual.SplitHeat.BeamModel.beta d)*(s+h)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hjpos : 0 < Dual.SplitHeat.BeamModel.beta d := Dual.SplitHeat.BeamModel.j_pos hd
  have hden : 1 + 2*Dual.SplitHeat.BeamModel.beta d ≠ 0 := by linarith
  field_simp [hden]
  ring_nf at hfirst hsecond ⊢
  rw [hfirst, hsecond]

/-- Physical cold anisotropy of one step; the distinguished hot coordinate is zero. -/
def physicalCoefficient {d : ℕ} (k : Fin d) (j δ : ℝ)
    (z : Fin d → ℝ) (b : Fin d) : ℝ :=
  if b = k then 0 else j * (δ - z b)

/-- Simplex constraints give exactly the coefficient hypotheses required by
the path covariance floor and the trace identity. -/
theorem physical_coefficients {d : ℕ} (k : Fin d) (j δ : ℝ)
    (z : Fin d → ℝ) (hd : 2 ≤ d) (hj : j * ((d : ℝ) - 1) = 1)
    (hzk : z k = 0)
    (hδ : 0 ≤ δ) (hz : ∀ b, 0 ≤ z b)
    (hs : ∑ b, z b = ((d : ℝ) - 1) * δ) :
    (physicalCoefficient k j δ z k = 0) ∧
    (∑ b, physicalCoefficient k j δ z b = 0) ∧
    (∀ b, -(1-j)*δ ≤ physicalCoefficient k j δ z b) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [physicalCoefficient]
  · have hsum : (∑ b, j * (δ-z b)) = j * ((d : ℝ)*δ - ∑ b, z b) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_sub_distrib]
      simp
    have hsplit :
        (∑ b, physicalCoefficient k j δ z b) =
          (∑ b, j * (δ-z b)) - j*(δ-z k) := by
      calc
        (∑ b, physicalCoefficient k j δ z b) =
            ∑ b, (j*(δ-z b) - if b = k then j*(δ-z b) else 0) := by
              apply Finset.sum_congr rfl
              intro b _
              by_cases hb : b = k
              · simp [physicalCoefficient, hb]
              · simp [physicalCoefficient, hb]
        _ = (∑ b, j*(δ-z b)) - ∑ b, (if b = k then j*(δ-z b) else 0) := by
              rw [Finset.sum_sub_distrib]
        _ = (∑ b, j*(δ-z b)) - j*(δ-z k) := by simp
    rw [hsplit, hsum, hs]
    rw [hzk]
    ring
  · intro b
    have hdreal : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hq : 1 ≤ (d : ℝ)-1 := by linarith
    have hjpos : 0 < j := by
      by_contra h
      have hjle : j ≤ 0 := le_of_not_gt h
      nlinarith [hj, hq]
    have hjle : j ≤ 1 := by
      have hmul : 0 ≤ j * (((d : ℝ)-1)-1) := mul_nonneg hjpos.le (by linarith)
      nlinarith [hj, hmul]
    by_cases hb : b = k
    · subst b
      simp [physicalCoefficient]
      nlinarith [mul_nonneg (sub_nonneg.mpr hjle) hδ]
    · unfold physicalCoefficient
      rw [ite_eq_right hb]
      have hzb : z b ≤ ((d : ℝ)-1)*δ := by
        have hsingle := Finset.single_le_sum (fun c _ => hz c) (Finset.mem_univ b)
        linarith [hs]
      have hmul : j*z b ≤ j*(((d : ℝ)-1)*δ) := mul_le_mul_of_nonneg_left hzb hjpos.le
      nlinarith [hj, hmul]
/-- Canonical nonnegative cold defects extracted from a Standard covariance. -/
def standardColdDefect {d : ℕ} (μ : MeasureTheory.Measure (Landau.Velocity.Space d)) (k : Fin d)
    (b : Fin d) : ℝ :=
  if b = k then 0 else
    (1 + Dual.SplitHeat.BeamModel.beta d - Landau.Velocity.diffusivity μ b) /
      Dual.SplitHeat.BeamModel.beta d

theorem standard_cold_defects {d : ℕ} {μ : MeasureTheory.Measure (Landau.Velocity.Space d)}
    (hs : Landau.Velocity.Standard μ) (hd : 2 ≤ d) (k : Fin d) :
    (standardColdDefect μ k k = 0) ∧
    (∀ b, 0 ≤ standardColdDefect μ k b) ∧
    (∑ b, standardColdDefect μ k b =
      ((d : ℝ)-1) * Landau.Velocity.diffusivity μ k) := by
  let j := Dual.SplitHeat.BeamModel.beta d
  let δ := Landau.Velocity.diffusivity μ k
  have hj : 0 < j := by dsimp [j]; exact Dual.SplitHeat.BeamModel.j_pos hd
  have hrel : j * ((d : ℝ)-1) = 1 := by
    dsimp [j, Dual.SplitHeat.BeamModel.beta]
    rw [Landau.Velocity.order]
    have hq : 0 < (d : ℝ)-1 := by
      have hdreal : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    field_simp [ne_of_gt hq]
  have hsumdiff : (∑ b, Landau.Velocity.diffusivity μ b) = d := hs.sum_diffusivity hd
  have hupper (b : Fin d) : Landau.Velocity.diffusivity μ b ≤ 1+j := by
    have hq : 0 < Landau.Velocity.order d := Landau.Velocity.order_pos hd
    have hn : Landau.Velocity.diffusivity μ b =
        ((d : ℝ)-Landau.Velocity.diagonal μ b) / Landau.Velocity.order d := rfl
    rw [hn]
    apply (div_le_iff₀ hq).2
    have hdiag := hs.diag_nonneg b
    rw [Landau.Velocity.order]
    nlinarith [hdiag, hrel]
  have hsumQ :
      (∑ b, (1+j-Landau.Velocity.diffusivity μ b)/j) =
        ((d : ℝ)*(1+j)-d)/j := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hsumdiff]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsumdef : (∑ b, standardColdDefect μ k b) =
      (∑ b, (1+j-Landau.Velocity.diffusivity μ b)/j) -
        (1+j-Landau.Velocity.diffusivity μ k)/j := by
    calc
      _ = ∑ b, ((1+j-Landau.Velocity.diffusivity μ b)/j -
          if b = k then (1+j-Landau.Velocity.diffusivity μ b)/j else 0) := by
            apply Finset.sum_congr rfl
            intro b _
            by_cases hb : b = k
            · simp [standardColdDefect, hb]
            · simp only [standardColdDefect, ite_eq_right hb]
              ring
      _ = (∑ b, (1+j-Landau.Velocity.diffusivity μ b)/j) -
          ∑ b, (if b = k then (1+j-Landau.Velocity.diffusivity μ b)/j else 0) := by
            rw [Finset.sum_sub_distrib]
      _ = _ := by simp
  refine ⟨by simp [standardColdDefect], ?_, ?_⟩
  · intro b
    by_cases hb : b = k
    · simp [standardColdDefect, hb]
    · unfold standardColdDefect
      simp only [ite_eq_right hb]
      exact div_nonneg (by linarith [hupper b]) hj.le
  · rw [hsumdef, hsumQ]
    field_simp [ne_of_gt hj]
    have hrelδ : j * ((d : ℝ)-1) * Landau.Velocity.diffusivity μ k =
        Landau.Velocity.diffusivity μ k := by rw [hrel]; ring
    nlinarith [hrelδ]

theorem pathHeatStep_nonneg {t : ℝ} {τ : ℕ → ℝ} {i : ℕ}
    (hi : τ i ≤ τ (i+1)) : 0 ≤ pathHeatStep t τ i := by
  unfold pathHeatStep
  apply sub_nonneg.mpr
  apply Real.exp_le_exp.mpr
  linarith

theorem pathDriftStep_nonneg {j t : ℝ} {τ : ℕ → ℝ} {i : ℕ}
    (hj : 0 ≤ j) (hi : τ i ≤ τ (i+1)) : 0 ≤ pathDriftStep j t τ i := by
  unfold pathDriftStep
  have hc : 0 < 1+2*j := by linarith
  apply div_nonneg _ hc.le
  apply sub_nonneg.mpr
  apply Real.exp_le_exp.mpr
  have hrate : 0 ≤ 2+4*j := by linarith
  nlinarith

theorem pathDriftStep_le_pathHeatStep {j t : ℝ} {τ : ℕ → ℝ} {i : ℕ}
    (hj : 0 ≤ j) (ha : 0 ≤ τ i) (hi : τ i ≤ τ (i+1)) :
    pathDriftStep j t τ i ≤ pathHeatStep t τ i := by
  let a := τ i
  let b := τ (i+1)
  let c := 1+2*j
  let x := b-a
  have hc : 1 ≤ c := by dsimp [c]; linarith
  have hx : 0 ≤ x := by dsimp [x,b,a]; linarith
  have hca : 0 ≤ c*a := mul_nonneg (by linarith [hc]) (by dsimp [a]; exact ha)
  have hB : Real.exp (-2*c*a) ≤ Real.exp (2*a) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hca, show 0 ≤ a from (by dsimp [a]; exact ha)]
  have hL : 1-Real.exp (-2*c*x) ≤ 2*c*x := by
    have h := Real.add_one_le_exp (-2*c*x)
    linarith
  have hE : 2*x ≤ Real.exp (2*x)-1 := by
    have h := Real.add_one_le_exp (2*x)
    linarith
  have hratio : (1-Real.exp (-2*c*x))/c ≤ Real.exp (2*x)-1 := by
    apply (div_le_iff₀ (by linarith [hc])).2
    nlinarith [hL, hE]
  have hleft :
      (Real.exp (-2*t-(2+4*j)*a)-Real.exp (-2*t-(2+4*j)*b))/c =
        Real.exp (-2*t) * Real.exp (-2*c*a) *
          ((1-Real.exp (-2*c*x))/c) := by
    rw [show (2+4*j) = 2*c by dsimp [c]; ring,
      show b = a+x by dsimp [x]; ring]
    rw [show -2*t-2*c*(a+x) = (-2*t-2*c*a)+(-2*c*x) by ring]
    have hAB : Real.exp (-2*t-2*c*a) =
        Real.exp (-2*t) * Real.exp (-2*c*a) := by
      rw [show -2*t-2*c*a = (-2*t)+(-2*c*a) by ring, Real.exp_add]
    have hABx : Real.exp (-2*t-2*c*a-2*c*x) =
        Real.exp (-2*t) * Real.exp (-2*c*a) * Real.exp (-2*c*x) := by
      rw [show -2*t-2*c*a-2*c*x = (-2*t-2*c*a)+(-2*c*x) by ring,
        Real.exp_add, hAB]
    rw [show -2*t-2*c*a + -2*c*x = -2*t-2*c*a-2*c*x by ring]
    rw [hAB, hABx]
    have hcpos : 0 < c := by linarith
    field_simp [ne_of_gt hcpos]
  have hright :
      Real.exp (-2*(t-b))-Real.exp (-2*(t-a)) =
        Real.exp (-2*t) * Real.exp (2*a) * (Real.exp (2*x)-1) := by
    rw [show b = a+x by dsimp [x]; ring,
      show -2*(t-(a+x)) = (-2*t+2*a)+2*x by ring,
      show -2*(t-a) = -2*t+2*a by ring]
    rw [Real.exp_add, Real.exp_add]
    ring
  rw [show pathDriftStep j t τ i =
      (Real.exp (-2*t-(2+4*j)*a)-Real.exp (-2*t-(2+4*j)*b))/c by
        dsimp [pathDriftStep,a,b,c]]
  rw [show pathHeatStep t τ i =
      Real.exp (-2*(t-b))-Real.exp (-2*(t-a)) by dsimp [pathHeatStep,a,b]]
  rw [hleft, hright]
  have hE0 : 0 ≤ Real.exp (-2*t) := (Real.exp_pos _).le
  have hA0 : 0 ≤ Real.exp (2*a) := (Real.exp_pos _).le
  have hfactor0 : 0 ≤ (1-Real.exp (-2*c*x))/c := by
    apply div_nonneg
    · have hle : Real.exp (-2*c*x) ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr (by nlinarith [hc,hx])
      simpa using hle
    · linarith [hc]
  have h1 := mul_le_mul_of_nonneg_right hB hfactor0
  have h2 := mul_le_mul_of_nonneg_left hratio hA0
  calc
    Real.exp (-2*t) * Real.exp (-2*c*a) * ((1-Real.exp (-2*c*x))/c) ≤
        Real.exp (-2*t) * (Real.exp (2*a) * ((1-Real.exp (-2*c*x))/c)) := by
          calc
            _ = Real.exp (-2*t) * (Real.exp (-2*c*a) * ((1-Real.exp (-2*c*x))/c)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 hE0
    _ ≤ Real.exp (-2*t) * (Real.exp (2*a) * (Real.exp (2*x)-1)) :=
      mul_le_mul_of_nonneg_left h2 hE0
    _ = Real.exp (-2*t) * Real.exp (2*a) * (Real.exp (2*x)-1) := by ring

end
end Landau.Sharp.Trace29
end
