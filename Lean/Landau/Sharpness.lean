module

public import Landau.BlendRatio

@[expose] public section

/-!
# Sharpness in every dimension and at every mass

For every interval and every smaller factor, there is a genuine weak
solution with smooth positive radial slices and finite production which
violates the proposed factor. The data are allowed to depend on the interval.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Radial
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {d : ℕ} {s t m c ε a b : ℝ}

structure SmoothRadial (f : ℝ → Space d → ℝ) : Prop where
  smooth : ∀ t, 0 ≤ t → ContDiff ℝ ∞ (f t)
  pos : ∀ t, 0 ≤ t → ∀ x, 0 < f t x
  radial : ∀ t, 0 ≤ t → ∀ x y, r2 x = r2 y → f t x = f t y
  finite : ∀ t, 0 ≤ t → closedD (f t) ≠ ⊤

theorem Radial.Blend.regular (h : Blend ε a b) (hd : 2 ≤ d) :
    SmoothRadial (path (d := d) ε a b) where
  smooth _ _ := two_smooth _ _ _
  pos _ ht := (h.evolve ht).positive
  radial _ _ := two_radial _ _ _
  finite _ ht := (h.evolve ht).finite hd

theorem SmoothRadial.rescale {f : ℝ → Space d → ℝ} (h : SmoothRadial f)
    (hf : DensitySolution f) (hm : 0 < m) :
    SmoothRadial ((translation 0).densityFlow m f) := by
  let P := translation (0 : Space d)
  have he (t : ℝ) : P.densityFlow m f t = fun x => m * P.jac * f (m*t) x := by
    funext x
    have he' : P.act x = x := by change x + 0 = x; simp
    simpa only [he',Similarity.densityFlow] using P.density_act m (f (m*t)) x
  change SmoothRadial (P.densityFlow m f)
  constructor
  · intro t ht
    rw [he]
    exact contDiff_const.mul (h.smooth _ (mul_nonneg hm.le ht))
  · intro t ht x
    rw [he]
    exact mul_pos (mul_pos hm P.jac_pos) (h.pos _ (mul_nonneg hm.le ht) _)
  · intro t ht x y hxy
    simp only [he,h.radial _ (mul_nonneg hm.le ht) _ _ hxy]
  · intro t ht
    have hp := mul_nonneg hm.le ht
    rw [Similarity.densityFlow,P.closedD_image hm (hf.slices _ hp)]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (h.finite _ hp)

theorem sharp_normalized (hd : 2 ≤ d) (hs : 0 ≤ s) (hst : s < t)
    (hc : c < Real.exp (-2*(t-s))) :
    ∃ f : ℝ → Space d → ℝ, DensitySolution f ∧ SmoothRadial f ∧
      (∀ u, 0 ≤ u → Isotropic (densityMeasure (f u))) ∧
      0 < closedD (f s) ∧ ENNReal.ofReal c * closedD (f s) < closedD (f t) := by
  have ht := hs.trans hst.le
  have hs' : max 0 c < factor (t-s) := max_lt (factor_pos _) hc
  obtain ⟨ε,a,b,h,h₀,hlt⟩ := approach hd hs ht hs'
  refine ⟨_,h.solution hd,h.regular hd,fun u hu => (h.evolve hu).isotropic d,
    (ENNReal.toReal_pos_iff.mp h₀).1,?_⟩
  have ha := (h.regular hd).finite s hs
  have hb := (h.regular hd).finite t ht
  refine lt_of_le_of_lt (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right 0 c)) _) ?_
  apply (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha) hb).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (le_max_left _ _)]
  exact hlt

theorem sharp_interval (hd : 2 ≤ d) (hm : 0 < m) (hs : 0 ≤ s) (hst : s < t)
    (hc : c < Real.exp (-2*m*(t-s))) :
    ∃ f : ℝ → Space d → ℝ, DensitySolution f ∧ SmoothRadial f ∧ initialMass f = m ∧
      0 < closedD (f s) ∧ ENNReal.ofReal c * closedD (f s) < closedD (f t) := by
  have hs' := mul_nonneg hm.le hs
  have ht' := mul_nonneg hm.le (hs.trans hst.le)
  rw [mul_assoc, mul_sub] at hc
  obtain ⟨f,h,hreg,hi,h₀,hlt⟩ :=
    sharp_normalized hd hs' (mul_lt_mul_of_pos_left hst hm) hc
  let P := translation (0 : Space d)
  have hp := ENNReal.ofReal_pos.mpr hm
  refine ⟨P.densityFlow m f,h.transform P hm,hreg.rescale h hm,?_,?_,?_⟩
  · rw [initialMass,Similarity.densityFlow,mul_zero,P.density_mass hm,
      (hi 0 le_rfl).mass_one,mul_one]
  · rw [Similarity.densityFlow,P.closedD_image hm (h.slices _ hs')]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hp.ne') h₀.ne')
  · rw [Similarity.densityFlow,Similarity.densityFlow,P.closedD_image hm (h.slices _ hs'),
      P.closedD_image hm (h.slices _ ht'),mul_left_comm]
    exact ENNReal.mul_lt_mul_right (pow_ne_zero 2 hp.ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hlt

theorem sharp_exponent (hd : 2 ≤ d) (hm : 0 < m) {r : ℝ} (hr : 2*m < r) (B : ℝ) :
    ∃ (f : ℝ → Space d → ℝ) (t : ℝ), 0 < t ∧ DensitySolution f ∧ SmoothRadial f ∧
      initialMass f = m ∧ 0 < closedD (f 0) ∧
      ENNReal.ofReal (B * Real.exp (-r*t)) * closedD (f 0) < closedD (f t) := by
  have ht : Tendsto (fun t => B * Real.exp ((2*m-r)*t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using!
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (sub_neg.mpr hr))).const_mul B
  obtain ⟨t,ht',hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually (gt_mem_nhds zero_lt_one))).exists
  have he : B * Real.exp (-r*t) < Real.exp (-2*m*(t-0)) := by
    rw [sub_zero,← div_lt_one (Real.exp_pos _),mul_div_assoc,← Real.exp_sub]
    convert hb using 3
    ring
  obtain ⟨f,h,hreg,hf,h₀,hlt⟩ := sharp_interval hd hm le_rfl ht' he
  exact ⟨f,t,ht',h,hreg,hf,h₀,hlt⟩

end
end Landau.Velocity
