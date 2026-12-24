module

public import NewBounds.Radial

@[expose] public section

/-! Exact constrained optimum for radial initial densities. The supremum
is over the paper's jointly measurable weak solutions, with smooth
positive normalized initial density. Only time zero is required radial. -/

namespace Landau.Velocity.Round
open MeasureTheory Set Filter Topology Dynamics Radial
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {d : ℕ} {C t E x y η : ℝ} {f : ℝ → Space d → ℝ}

def constrained (d : ℕ) (t : ℝ) (B : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (f : ℝ → Space d → ℝ) (_ : JQHL.SmoothInitial f)
    (_ : ∀ v w, r2 v = r2 w → f 0 v = f 0 w)
    (_ : closedD (f 0) ≤ B), closedD (f t)

theorem increasing (hC : 0 < C) (ht : 0 < t) (hx : 0 ≤ x) (hxy : x ≤ y) :
    decayProfile C t x ≤ decayProfile C t y := by
  have hu := Real.exp_pos (-2*t)
  have hs : 0 < 1-Real.exp (-2*t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hy := hx.trans hxy
  unfold decayProfile
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left hxy hu.le]

theorem monotone (hC : 0 < C) (ht : 0 < t) :
    Monotone (extendedDecayProfile C t) := by
  intro x y hxy
  by_cases hi : y = ⊤
  · rw [hi,extendedDecayProfile_top ht]
    exact extended_cap hC ht x
  have hx := ne_top_of_le_ne_top hi hxy
  simp only [extendedDecayProfile,hx,hi,ite_false]
  exact ENNReal.ofReal_le_ofReal (increasing hC ht ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hi hxy))

theorem upper (hd : 2 ≤ d) (ht : 0 < t) (B : ℝ≥0∞) :
    constrained d t B ≤ extendedDecayProfile d t B := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine iSup_le fun g => iSup_le fun hg => iSup_le fun hr => iSup_le fun hb => ?_
  have hg₀ : JQHL.positivePart g 0 = g 0 := funext fun v => max_eq_left (hg.pos v).le
  have ha := initial hg.datum.toDensitySolution (normalized_of_datum hg.datum)
    (hg₀.symm ▸ hr) le_rfl ht
  rw [sub_zero,hg₀] at ha
  have he : JQHL.positivePart g t =ᵐ[volume] g t := (hg.slices t ht.le).ae
  rw [← closedD_congr he]
  exact ha.trans (monotone hp ht hb)

theorem enter {B : ℝ≥0∞} (ht : 0 < t) (h : SmoothDatum f)
    (hr : ∀ v w, r2 v = r2 w → f 0 v = f 0 w)
    (hb : closedD (f 0) ≤ B) : closedD (f t) ≤ constrained d t B := by
  have he := (h.slices _ le_rfl).ballDensity_eq
    (ν := densityPath f) rfl le_rfl h.smooth.continuous
  have hj := (JQHL.joint_version h.toDensitySolution).2 t ht.le
  rw [← closedD_congr hj]
  exact le_iSup_of_le _ (le_iSup_of_le (JQHL.from_smooth h)
    (le_iSup_of_le (by rw [he]; exact hr) (le_iSup_of_le (by rw [he]; exact hb) le_rfl)))

theorem approach_lower {B : ℝ≥0∞} (hd : 2 ≤ d) (ht : 0 < t) (hη : Fraction η)
    (hb : ENNReal.ofReal (limitD d η 0) < B) :
    ENNReal.ofReal (limitD d η t) ≤ constrained d t B := by
  apply le_of_tendsto (ENNReal.tendsto_ofReal (hη.production_limit hd ht.le))
  have hv := (ENNReal.tendsto_ofReal (hη.production_limit hd le_rfl)).eventually_lt_const hb
  filter_upwards [Ioo_mem_nhdsGT hη.pos,hv] with ε he hx
  have h := hη.blend he
  unfold profile at hx ⊢
  rw [ENNReal.ofReal_toReal ((h.regular hd).finite 0 le_rfl)] at hx
  rw [ENNReal.ofReal_toReal ((h.regular hd).finite t ht.le)]
  exact enter ht (h.datum hd) (fun _ _ => two_radial _ _ _ _ _) hx.le

theorem lower_finite (hd : 2 ≤ d) (ht : 0 < t) (hE : 0 < E) :
    ENNReal.ofReal (decayProfile d t E) ≤ constrained d t (ENNReal.ofReal E) := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let z : ℝ := E / (d+E)
  have hz : Fraction z :=
    ⟨div_pos hE (by positivity),(div_lt_one (by positivity)).mpr (by linarith)⟩
  have hzero : limitD d z 0 = E := by
    have hz' := hz.remains le_rfl
    rw [hz.limit_form d le_rfl]
    simp only [remaining,factor,mul_zero,Real.exp_zero,one_mul,mul_one] at hz' ⊢
    rw [div_eq_iff hz'.ne']
    unfold z
    field_simp
    ring
  have he : limitD d z t = decayProfile d t E := by
    have hu := hz.remains ht.le
    have hf : 0 < 1-Real.exp (-2*t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hv : 0 < 1+(1-Real.exp (-2*t))*E/d := by positivity
    rw [hz.limit_form d ht.le,decayProfile,div_eq_div_iff hu.ne' hv.ne']
    unfold remaining factor z
    field_simp
    ring
  have hl : ContinuousAt (fun y => limitD d y t) z := by
    unfold limitD
    have hden := (hz.remains ht.le).ne'
    have hr : ContinuousAt (fun y => remaining y t) z := by unfold remaining; fun_prop
    exact ((continuousAt_const.div hr hden).sub continuousAt_const)
  rw [← he]
  apply le_of_tendsto (ENNReal.tendsto_ofReal (hl.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio z))))
  filter_upwards [Ioo_mem_nhdsLT hz.pos] with v hv
  have hu : Fraction v := ⟨hv.1,hv.2.trans hz.small⟩
  apply approach_lower hd ht hu
  apply (ENNReal.ofReal_lt_ofReal_iff hE).mpr
  rw [← hzero,limitD,limitD]
  apply sub_lt_sub_right
  apply div_lt_div_of_pos_left hp (hz.remains le_rfl)
  simp only [remaining,factor,mul_zero,Real.exp_zero,one_mul]
  exact sub_lt_sub_left hv.2 _

theorem optimal (hd : 2 ≤ d) (ht : 0 < t) (B : ℝ≥0∞) :
    constrained d t B = extendedDecayProfile d t B := by
  refine le_antisymm (upper hd ht B) ?_
  by_cases hi : B = ⊤
  · rw [hi,extendedDecayProfile_top ht,decayCap]
    apply le_of_tendsto (ENNReal.tendsto_ofReal (limitD_top d ht))
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with η hη
    exact approach_lower hd ht ⟨hη.1,hη.2⟩ ENNReal.ofReal_lt_top
  by_cases hz : B = 0
  · simp [hz,extendedDecayProfile,decayProfile]
  have ha := lower_finite hd ht (ENNReal.toReal_pos hz hi)
  rw [ENNReal.ofReal_toReal hi] at ha
  simpa [extendedDecayProfile,hi] using ha

end
end Landau.Velocity.Round
