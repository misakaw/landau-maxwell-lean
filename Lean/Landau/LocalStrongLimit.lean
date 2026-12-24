module

public import Landau.LocalCompletion

@[expose] public section

/-! Strong compactness of the restricted profiles with moment and power control. -/

namespace Landau.Velocity.LocalLimit
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000

variable {d : ℕ} {C B R ε : ℝ} {f g u : Space d → ℝ}

variable {ι : Type*} {l : Filter ι} {F G : ι → Space d → ℝ}

variable {M p L : ℝ}

theorem Moment.of_L1 {F : ℕ → Space d → ℝ} (h : Density f)
    (hf : ∀ n, Moment (F n) M) (ht : Tendsto (fun n => gap (F n) f) atTop (𝓝 0)) :
    Moment f M := by
  have hm : 0 ≤ M := (integral_nonneg (fun x =>
    mul_nonneg ((hf 0).nonneg x) (r2_nonneg x))).trans (hf 0).bound
  obtain ⟨u,hu⟩ := limit_ae h (fun n => (hf n).toDensity) ht
  let G := fun n x => F (u n) x * r2 x
  have ha (n : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (G n x)) volume :=
    (hf (u n)).second.aemeasurable.ennreal_ofReal
  have hb (n : ℕ) : (∫⁻ x, ENNReal.ofReal (G n x)) ≤ ENNReal.ofReal M := by
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal (hf (u n)).second (ae_of_all _
      (fun x => mul_nonneg ((hf _).nonneg _) (r2_nonneg x)))]
    exact ENNReal.ofReal_le_ofReal (hf _).bound
  have he : (∫⁻ x, ENNReal.ofReal (f x * r2 x)) ≤ ENNReal.ofReal M := by
    have hx := lintegral_liminf_le' (u := atTop) ha
    refine le_trans ?_ (hx.trans (liminf_le_of_frequently_le (Eventually.of_forall hb).frequently))
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [hu] with x h'
    exact (ENNReal.tendsto_ofReal (h'.mul_const (r2 x))).liminf_eq.symm
  have hv : AEStronglyMeasurable (fun x => f x * r2 x) volume :=
    h.integrable.aestronglyMeasurable.mul smooth_r2.continuous.aestronglyMeasurable
  have hn : 0 ≤ᵐ[volume] (fun x => f x*r2 x) :=
    ae_of_all _ (fun x => mul_nonneg (h.nonneg x) (r2_nonneg _))
  refine ⟨h,⟨hv,(hasFiniteIntegral_iff_ofReal hn).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hv]
  exact ENNReal.toReal_le_of_le_ofReal hm he

theorem power_mono (hg : Density g) (hgf : ∀ x, g x ≤ f x)
    (hp : 0 ≤ p) (hf : PowerControl f p L) : PowerControl g p L := by
  have hm : AEStronglyMeasurable (fun x => g x ^ p) volume :=
    (Real.continuous_rpow_const hp).comp_aestronglyMeasurable hg.integrable.aestronglyMeasurable
  have hh (x) := Real.rpow_le_rpow (hg.nonneg x) (hgf x) hp
  have hi := hf.integrable.mono' hm (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hg.nonneg x) _)]; exact hh x)
  exact ⟨hi,(integral_mono hi hf.integrable hh).trans hf.bound⟩

theorem strong_limit [l.IsCountablyGenerated] [l.NeBot]
    (ht : TestLimits l F) (hd : 2 ≤ d)
    (hf : ∀ᶠ i in l, Density (F i) ∧ Measurable (F i) ∧ (∫ x, F i x) ≤ 1 ∧ Approximated (F i) C)
    (ha : AgreesLocally l F G) (hm : ∀ᶠ i in l, Moment (G i) M ∧ ∀ x, G i x ≤ F i x) :
    ∃ f p L, Moment f M ∧ 1 < p ∧ PowerControl f p L ∧
      (∀ᶠ i in l, PowerControl (G i) p L) ∧ Tendsto (fun i => gap (G i) f) l (𝓝 0) := by
  have hu : ∀ᶠ i in l, Control (F i) (d*|C|) := hf.mono (fun i h =>
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.shift h.1⟩)
  obtain ⟨f,hf',ht'⟩ := cauchy_limit (hm.mono fun _ h => h.1.toDensity)
    (fun _ he => ht.cauchy hu (by positivity) ha (hm.mono fun _ h => h.1) he)
  obtain ⟨p,L,hp,hl,hp'⟩ := power_of_approx hd C
  have hpos := zero_le_one.trans hp.le
  have hb : ∀ᶠ i in l, PowerControl (G i) p L := by
    filter_upwards [hm,hf] with i hi hj
    exact power_mono hi.1.toDensity hi.2 hpos (hp' _ hj.1 hj.2.2.2)
  obtain ⟨v,hv,hvv⟩ := extract (hm.and hb)
  have hi (n : ℕ) := (hvv n).1.1
  have hc := ht'.comp hv
  exact ⟨f,p,L,Moment.of_L1 hf' hi hc,hp,
    PowerControl.of_L1 hf' hpos hl (fun n => (hi n).toDensity) (fun n => (hvv n).2) hc,hb,ht'⟩

end
end Landau.Velocity.LocalLimit
