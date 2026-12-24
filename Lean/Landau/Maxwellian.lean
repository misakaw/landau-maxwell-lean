module

public import Landau.Equilibrium
public import Landau.SharpComparison

@[expose] public section

/-! Zero closed production and equality in the physical exponential estimate. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Dynamics
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {ρ σ : Space d → ℝ} {k : ℝ}

/-- The usual isotropic Maxwellians with positive mass and temperature. -/
def Maxwellian (ρ : Space d → ℝ) : Prop :=
  ∃ (m T : ℝ) (c : Space d), 0 < m ∧ 0 < T ∧
    ρ =ᵐ[volume] fun x => m * gauss T (x-c)

namespace Similarity
variable (P : Similarity d)

theorem quasi : QuasiMeasurePreserving P.act volume volume :=
  ⟨P.measurable.aemeasurable,by rw [P.volume_map]; exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩

theorem density_congr (k : ℝ) (he : ρ =ᵐ[volume] σ) :
    P.density k ρ =ᵐ[volume] P.density k σ := by
  filter_upwards [P.symm.quasi.ae_eq_comp he] with x hx
  exact congrArg (fun a => k * P.jac * a) hx

theorem symm_radius (x : Space d) :
    r2 (P.symm.act x) = P.factor⁻¹ * r2 (x - P.offset) := by
  have he : P.symm.act x = P.L.symm (x - P.offset) := by simp [act,symm,sub_eq_add_neg]
  rw [he]
  exact P.symm.square _

theorem density_gauss (hk : 0 < k) :
    P.density k (gauss 1) = fun x => k * gauss P.factor (x-P.offset) := by
  let A (s : ℝ) := (Real.sqrt (Real.pi*(2*s)))⁻¹ ^ d
  let b := k * P.jac * A 1 / A P.factor
  have hT := P.pos
  have hp : 0 < A P.factor := by unfold A; positivity
  have he : P.density k (gauss 1) = fun x => b * gauss P.factor (x-P.offset) := by
    funext x
    have hz : -(P.factor⁻¹ * r2 (x-P.offset))/(2*1) = -r2 (x-P.offset)/(2*P.factor) := by
      field_simp
    rw [density,gauss,gauss,P.symm_radius,hz]
    change k * P.jac * (A 1 * _) = b * (A P.factor * _)
    unfold b
    field_simp
  have hm := (P.density_valid hk (gauss_density d zero_lt_one)).mass_eq
  rw [P.density_mass hk,(gauss_isotropic d).mass_one,mul_one,he,integral_const_mul,
    integral_sub_right_eq_self,integral_gauss d P.pos,mul_one] at hm
  rw [he,← hm]

theorem prescribed (c : Space d) {T : ℝ} (hT : 0 < T) :
    ∃ P : Similarity d, P.factor = T ∧ P.offset = c := by
  let Q := Principal.change (1 : Principal.Frame d) 0 (Real.sqrt_pos.mpr hT)
  exact ⟨{Q with offset := c},Real.sq_sqrt hT.le,rfl⟩

end Similarity

theorem Maxwellian.zero (h : Maxwellian ρ) (hd : 2 ≤ d) : closedD ρ = 0 := by
  obtain ⟨m,T,c,hm,hT,he⟩ := h
  obtain ⟨P,hP,hc⟩ := Similarity.prescribed c hT
  have hz := P.closedD_image hm (gauss_density d zero_lt_one)
  rw [P.density_gauss hm,hP,hc,closedD_gauss hd,mul_zero] at hz
  exact (closedD_congr he).trans hz

theorem Density.zero_iff (h : Density ρ) (hd : 2 ≤ d)
    (h₂ : SecondMoments (densityMeasure ρ)) (hm : 0 < mass (densityMeasure ρ)) :
    closedD ρ = 0 ↔ Maxwellian ρ := by
  refine ⟨fun hz => ?_,fun hg => hg.zero hd⟩
  obtain ⟨P,hP⟩ := h.normalization hd h₂ hm
  let k := (mass (densityMeasure ρ))⁻¹
  have hk : 0 < k := inv_pos.mpr hm
  have hs : Standard (densityMeasure (P.density k ρ)) := by
    rw [P.density_image hk]
    exact hP
  have he := (P.density_valid hk h).gaussian_of_zero hs hd
    (by rw [P.closedD_image hk h,hz,mul_zero])
  have hf := P.symm.density_congr k⁻¹ he
  rw [P.density_symm hk,P.symm.density_gauss (inv_pos.mpr hk)] at hf
  exact ⟨_,_,_,inv_pos.mpr hk,P.symm.pos,hf⟩

theorem RationalEstimate.equality_iff {f : ℝ → Space d → ℝ} {a b : ℝ}
    (h : RationalEstimate f) (hf : DensitySolution f) (ha : 0 ≤ a) (hab : a < b)
    (hm : 0 < mass (densityMeasure (f a))) :
    closedD (f b) = ENNReal.ofReal (Real.exp (-2 * initialMass f * (b-a))) * closedD (f a) ↔
      Maxwellian (f a) := by
  rw [← (hf.slices a ha).zero_iff hf.weakEq.dim (hf.weakEq.second a ha) hm]
  constructor
  · intro he
    by_contra hn
    exact (h.strict hf ha hab (pos_iff_ne_zero.mpr hn)).ne he
  · intro hz
    have hl := h.exponential hf ha hab.le
    rw [hz,mul_zero] at hl ⊢
    exact le_antisymm hl bot_le

end
end Landau.Velocity
