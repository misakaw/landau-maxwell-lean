module

public import Landau.Paper
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! Section 10. Rescaling the collision kernel at fixed mass.
The change of variables is verified in the weak formulation, including
joint measurability, without differentiating the solution in time. -/

namespace Landau.Paper
open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ : V d → ℝ} {a c m s t : ℝ}

/-- Replace A by c A in both parts of the collision operator. -/
structure Clocked (c : ℝ) (f : ℝ → V d → ℝ) (f₀ : V d → ℝ) : Prop where
  initial : f 0 =ᵐ[volume] f₀
  slices : ∀ t, 0 ≤ t → Admissible (f t)
  jointly : AEMeasurable (Function.uncurry f) ((volume.restrict (Ici (0:ℝ))).prod volume)
  bounded : ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ t ∈ Icc 0 T, (∫ v, f t v * radiusSq v) ≤ C
  pairing : ∀ φ : V d → ℝ, Continuous φ → HasCompactSupport φ →
    ContinuousOn (fun t => ∫ v, f t v * φ v) (Ici 0)
  absolute : ∀ φ : V d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ t, 0 ≤ t → Integrable (collision (f t) φ)
  equation : ∀ φ : V d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Velocity.TimeEquation (fun t => ∫ v, f t v * φ v)
      (fun t => c * ∫ p, collision (f t) φ p)

theorem clock_one : Clocked 1 f f₀ ↔ Solution f f₀ := by
  constructor
  · intro h
    refine ⟨h.initial,h.slices,h.jointly,h.bounded,h.pairing,h.absolute,?_⟩
    intro φ hφ hk η hη hc hp
    have he := h.equation φ hφ hk η ⟨hη,hc,hp⟩
    simp only [one_mul] at he
    exact ⟨he.integrable,he.value⟩
  · intro h
    refine ⟨h.initial,h.slices,h.jointly,h.bounded,h.pairing,h.absolute,?_⟩
    intro φ hφ hk η he
    simp only [one_mul]
    have hm := h.equation φ hφ hk η he.smooth he.compact he.positive
    exact ⟨hm.1,hm.2⟩

theorem Clocked.speed (h : Clocked c f f₀) (ha : 0 < a) :
    Clocked (a*c) (fun t => f (a*t)) f₀ := by
  have hmap : MapsTo (fun t => a*t) (Ici 0) (Ici 0) :=
    fun _ ht => mul_nonneg ha.le ht
  refine ⟨by simpa only [mul_zero] using h.initial,fun _ ht => h.slices _ (hmap ht),?_,?_,
    fun φ hφ hk => (h.pairing φ hφ hk).comp (continuous_const.mul continuous_id).continuousOn
      hmap,fun _ hφ hk _ ht => h.absolute _ hφ hk _ (hmap ht),?_⟩
  · have hq : QuasiMeasurePreserving (fun t => a*t) volume volume :=
      Measure.quasiMeasurePreserving_smul volume ha.ne'
    exact h.jointly.comp_quasiMeasurePreserving ((hq.restrict hmap).prodMap
      (QuasiMeasurePreserving.id volume))
  · intro T hT
    obtain ⟨C,hC⟩ := h.bounded _ (hmap hT)
    exact ⟨C,fun _ ht => hC _ ⟨hmap ht.1,mul_le_mul_of_nonneg_left ht.2 ha.le⟩⟩
  · intro φ hφ hk η he
    have hm := ((h.equation φ hφ hk).dilate ha η he).scale a⁻¹
    rw [mul_zero] at hm
    apply hm.congr
    intro t
    unfold Velocity.weakIntegrand
    field_simp

theorem clock_iff (hc : 0 < c) :
    Clocked c f f₀ ↔ Solution (fun r => f (c⁻¹*r)) f₀ := by
  constructor
  · intro h
    apply clock_one.mp
    simpa only [inv_mul_cancel₀ hc.ne'] using h.speed (inv_pos.mpr hc)
  · intro h
    simpa only [inv_mul_cancel_left₀ hc.ne',mul_one] using (clock_one.mpr h).speed hc

/-- Entropy production per unit of the new time variable. -/
def productionFor (c : ℝ) (ρ : V d → ℝ) : ℝ≥0∞ := ENNReal.ofReal c * production ρ

theorem Clocked.exponential (h : Clocked c f f₀) (hd : 2 ≤ d) (hc : 0 < c) (hm : 0 < m)
    (hmass : (∫ v, f₀ v) = m) (hs : 0 ≤ s) (hst : s ≤ t) :
    productionFor c (f t) ≤ ENNReal.ofReal (Real.exp (-2*m*c*(t-s))) * productionFor c (f s) := by
  have hq := no_wait hd ((clock_iff hc).mp h) hm hmass (mul_nonneg hc.le hs)
    (mul_le_mul_of_nonneg_left hst hc.le)
  rw [inv_mul_cancel_left₀ hc.ne',inv_mul_cancel_left₀ hc.ne',← mul_sub,← mul_assoc] at hq
  unfold productionFor
  rw [mul_left_comm _ (ENNReal.ofReal c)]
  exact mul_le_mul_right hq _

theorem Clocked.optimal (hd : 2 ≤ d) (hc : 0 < c) (hm : 0 < m) (hs : 0 ≤ s) (hst : s < t)
    {b : ℝ} (hb : b < Real.exp (-2*m*c*(t-s))) :
    ∃ f : ℝ → V d → ℝ, Clocked c f (f 0) ∧ (∫ v, f 0 v) = m ∧
      (∀ u, 0 ≤ u → ContDiff ℝ ∞ (f u) ∧ (∀ v, 0 < f u v) ∧
        (∀ x y, radiusSq x = radiusSq y → f u x = f u y) ∧ productionFor c (f u) ≠ ⊤) ∧
      0 < productionFor c (f s) ∧
        ENNReal.ofReal b * productionFor c (f s) < productionFor c (f t) := by
  rw [mul_assoc (-2*m),mul_sub] at hb
  obtain ⟨g,hg,hgm,hr,hp,hv⟩ := optimal_factor hd hm (mul_nonneg hc.le hs)
    (mul_lt_mul_of_pos_left hst hc) hb
  have h := (clock_one.mpr hg).speed hc
  rw [mul_one] at h
  refine ⟨fun r => g (c*r),by simpa only [mul_zero] using h,by simpa only [mul_zero] using hgm,
    fun u hu => ?_,ENNReal.mul_pos (ENNReal.ofReal_ne_zero_iff.mpr hc) hp.ne',?_⟩
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := hr _ (mul_nonneg hc.le hu)
    exact ⟨h₁,h₂,h₃,ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₄⟩
  · unfold productionFor
    rw [mul_left_comm]
    exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top hv

theorem unscaled_kernel (hd : 2 ≤ d) (x : V d) (i j : Fin d) :
    ((d:ℝ)-1) * A x i j = (if i = j then radiusSq x else 0) - x i * x j := by
  have h : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')

theorem unscaled_bound (hd : 2 ≤ d) (h : Clocked ((d:ℝ)-1) f f₀) (hm : 0 < m)
    (hmass : (∫ v, f₀ v) = m) (hs : 0 ≤ s) (hst : s ≤ t) :
    productionFor (d-1) (f t) ≤
      ENNReal.ofReal (Real.exp (-2*m*(d-1)*(t-s))) * productionFor (d-1) (f s) :=
  h.exponential hd (sub_pos.mpr (by exact_mod_cast (show 1 < d by omega))) hm hmass hs hst

end
end Landau.Paper
