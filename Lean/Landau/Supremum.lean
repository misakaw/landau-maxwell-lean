module

public import Landau.Sharpness

@[expose] public section

/-! Uniform production at a fixed positive time. We allow any covariance
with prescribed trace in the supremum. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Radial
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {d : ℕ} {t η : ℝ} {f : ℝ → Space d → ℝ}

structure SmoothDatum (f : ℝ → Space d → ℝ) : Prop extends DensitySolution f where
  smooth : ContDiff ℝ ∞ (f 0)
  pos : ∀ x, 0 < f 0 x
  unit : initialMass f = 1
  centered : ∀ i, firstMoment (densityMeasure (f 0)) i = 0
  trace : (∫ x, r2 x ∂densityMeasure (f 0)) = d

def supremumD (d : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (f : ℝ → Space d → ℝ) (_ : SmoothDatum f), closedD (f t)

theorem SmoothDatum.le_sup (h : SmoothDatum f) (t : ℝ) : closedD (f t) ≤ supremumD d t :=
  le_iSup_of_le f (le_iSup_of_le h le_rfl)

theorem Radial.Blend.datum {ε a b : ℝ} (h : Blend ε a b) (hd : 2 ≤ d) :
    SmoothDatum (path (d := d) ε a b) := by
  have hi := (h.evolve (le_refl (0:ℝ))).isotropic d
  exact ⟨h.solution hd,(h.regular hd).smooth 0 le_rfl,(h.regular hd).pos 0 le_rfl,
    hi.mass_one,hi.centered,hi.total.value⟩

theorem Radial.Fraction.limit_le (h : Fraction η) (hd : 2 ≤ d) (ht : 0 ≤ t) :
    ENNReal.ofReal (limitD d η t) ≤ supremumD d t := by
  apply le_of_tendsto (ENNReal.tendsto_ofReal (h.production_limit hd ht))
  filter_upwards [Ioo_mem_nhdsGT h.pos] with ε he
  rw [profile,ENNReal.ofReal_toReal (((h.blend he).regular hd).finite t ht)]
  exact ((h.blend he).datum hd).le_sup t

theorem Radial.limitD_top (d : ℕ) (ht : 0 < t) :
    Tendsto (fun η => limitD d η t) (𝓝[<] 1) (𝓝 (d / (Real.exp (2*t)-1))) := by
  have hf : factor t < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have ha : ContinuousAt (fun η => limitD d η t) 1 := by
    unfold limitD remaining
    fun_prop (disch := simp only [mul_one]; exact (sub_pos.mpr hf).ne')
  have he : limitD d 1 t = d / (Real.exp (2*t)-1) := by
    have hp := Real.exp_pos (2*t)
    have hq := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith : 0 < 2*t))
    have hg : 0 < 1-(Real.exp (2*t))⁻¹ := by
      rw [← Real.exp_neg,← neg_mul]
      exact sub_pos.mpr hf
    rw [limitD,remaining,factor,mul_one,neg_mul,Real.exp_neg]
    field_simp
    ring
  rw [← he]
  exact ha.continuousWithinAt

theorem supremum_lower (hd : 2 ≤ d) (ht : 0 < t) :
    ENNReal.ofReal (d / (Real.exp (2*t)-1)) ≤ supremumD d t := by
  apply le_of_tendsto (ENNReal.tendsto_ofReal (limitD_top d ht))
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with η he
  exact (show Fraction η from ⟨he.1,he.2⟩).limit_le hd ht.le

theorem supremum_upper_of_comparison
    (H : ∀ f : ℝ → Space d → ℝ, DensitySolution f → RationalEstimate f)
    (ht : 0 < t) :
    supremumD d t ≤ ENNReal.ofReal (128*d / (Real.exp (2*t)-1)) := by
  apply iSup_le
  intro f
  apply iSup_le
  intro h
  have he := RationalEstimate.cap (H f h.toDensitySolution) h.toDensitySolution le_rfl ht
  simpa only [perMass,h.unit,ENNReal.ofReal_one,one_pow,div_one,mul_one,sub_zero] using he

end
end Landau.Velocity
