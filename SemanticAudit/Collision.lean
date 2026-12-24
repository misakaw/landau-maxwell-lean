module

public import SemanticAudit.Decay

@[expose] public section

/-! The paper's two-particle entropy production and its score representation. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Landau

variable {d : ℕ} {h : V d → ℝ} {p : V d → V d}

/-- Equation (1.2), written on the Lebesgue product space. -/
def collisionD (h : V d → ℝ) (p : V d → V d) : ℝ≥0∞ :=
  ENNReal.ofReal (1/2) * ∫⁻ z : V d × V d,
    ENNReal.ofReal (h z.1 * h z.2 *
      Velocity.tensorForm (z.1-z.2) (p z.1-p z.2)) ∂(volume.prod volume)

theorem collisionD_eq (hh : Admissible h) (hp : AEMeasurable p volume) :
    collisionD h p = Velocity.collisionProduction (Velocity.densityMeasure h) p := by
  let μ := Velocity.densityMeasure h
  let arg : V d × V d → V d × V d := fun z =>
    (z.1-z.2, p z.1-p z.2)
  let form : V d × V d → ℝ := fun z => Velocity.tensorForm z.1 z.2
  let q : V d × V d → ℝ := form ∘ arg
  have hq : AEMeasurable q (volume.prod volume) := by
    have harg : AEMeasurable arg (volume.prod volume) := by
      dsimp [arg]
      exact (continuous_fst.sub continuous_snd).aemeasurable.prodMk
        (hp.comp_fst.sub hp.comp_snd)
    have hform : Continuous form := by
      dsimp [form]
      unfold Velocity.tensorForm
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      have hcoef : Continuous (fun z : V d × V d => Velocity.tensor z.1 i j) := by
        unfold Velocity.tensor
        by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> fun_prop
      have hprod : Continuous (fun z : V d × V d => z.2 i * z.2 j) := by
        fun_prop
      exact hcoef.mul hprod
    exact hform.measurable.comp_aemeasurable harg
  have hbase : AEMeasurable (fun z : V d × V d => ENNReal.ofReal (q z))
      (volume.prod volume) := hq.ennreal_ofReal
  have hhalf : AEMeasurable
      (fun z : V d × V d => ENNReal.ofReal ((1/2:ℝ) * q z))
      (volume.prod volume) := (hq.const_mul (1/2:ℝ)).ennreal_ofReal
  have hμac : μ.prod μ ≪ volume.prod volume := by
    exact (Velocity.density_ac h).prod (Velocity.density_ac h)
  have hbaseμ : AEMeasurable (fun z : V d × V d => ENNReal.ofReal (q z))
      (μ.prod μ) := hbase.mono_ac hμac
  have hweight : AEMeasurable (Velocity.JQHL.weight h) (volume.prod volume) :=
    (hh.2.1.aemeasurable.ennreal_ofReal.comp_fst).mul
      hh.2.1.aemeasurable.ennreal_ofReal.comp_snd
  have hraw : AEMeasurable
      (fun z : V d × V d => ENNReal.ofReal (h z.1 * h z.2 * q z))
      (volume.prod volume) := by
    have hm : AEMeasurable
        (fun z : V d × V d => Velocity.JQHL.weight h z * ENNReal.ofReal (q z))
        (volume.prod volume) := hweight.mul hbase
    have hv : ∀ᵐ z : V d × V d ∂volume.prod volume, 0 ≤ h z.1 :=
      Measure.quasiMeasurePreserving_fst.ae hh.1
    have hw : ∀ᵐ z : V d × V d ∂volume.prod volume, 0 ≤ h z.2 :=
      Measure.quasiMeasurePreserving_snd.ae hh.1
    apply AEMeasurable.congr hm
    filter_upwards [hv, hw] with z hv hw
    simp only [Velocity.JQHL.weight]
    rw [← ENNReal.ofReal_mul hv, ← ENNReal.ofReal_mul (mul_nonneg hv hw)]
  have hslice : Velocity.JQHL.Slice h :=
    Landau.Paper.admissible_iff.mp (Article.admissible_iff.mp hh)
  have hμprod : μ.prod μ = volume.withDensity (Velocity.JQHL.weight h) :=
    hslice.product
  have hpoint : ∀ᵐ z : V d × V d ∂volume.prod volume,
      Velocity.JQHL.weight h z * ENNReal.ofReal ((1/2:ℝ) * q z) =
        ENNReal.ofReal (1/2) * ENNReal.ofReal
          (h z.1 * h z.2 * q z) := by
    have hv : ∀ᵐ z : V d × V d ∂volume.prod volume, 0 ≤ h z.1 :=
      Measure.quasiMeasurePreserving_fst.ae hh.1
    have hw : ∀ᵐ z : V d × V d ∂volume.prod volume, 0 ≤ h z.2 :=
      Measure.quasiMeasurePreserving_snd.ae hh.1
    filter_upwards [hv, hw] with z hv hw
    simp only [Velocity.JQHL.weight]
    calc
      ENNReal.ofReal (h z.1) * ENNReal.ofReal (h z.2) *
          ENNReal.ofReal ((1/2:ℝ) * q z) =
          ENNReal.ofReal (h z.1 * h z.2 * ((1/2:ℝ) * q z)) := by
        rw [← ENNReal.ofReal_mul hv, ← ENNReal.ofReal_mul (mul_nonneg hv hw)]
      _ = ENNReal.ofReal (h z.1 * h z.2) *
          ENNReal.ofReal ((1/2:ℝ) * q z) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hv hw)]
      _ = ENNReal.ofReal (1/2) *
          ENNReal.ofReal (h z.1 * h z.2 * q z) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hv hw),
          ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/2:ℝ))]
        congr 1
        ring
  calc
    collisionD h p = ENNReal.ofReal (1/2) *
        ∫⁻ z : V d × V d,
          ENNReal.ofReal (h z.1 * h z.2 * q z) ∂(volume.prod volume) := rfl
    _ = ∫⁻ z : V d × V d,
          ENNReal.ofReal (1/2) * ENNReal.ofReal (h z.1 * h z.2 * q z)
          ∂(volume.prod volume) := by
      symm
      exact lintegral_const_mul'' (ENNReal.ofReal (1/2)) hraw
    _ = ∫⁻ z : V d × V d,
          Velocity.JQHL.weight h z * ENNReal.ofReal ((1/2:ℝ) * q z)
          ∂(volume.prod volume) := by
      apply lintegral_congr_ae
      filter_upwards [hpoint] with z hz
      exact hz.symm
    _ = ∫⁻ z : V d × V d,
          ENNReal.ofReal ((1/2:ℝ) * q z) ∂μ.prod μ := by
      rw [hμprod]
      symm
      exact lintegral_withDensity_eq_lintegral_mul₀
        (μ := volume.prod volume) hweight hhalf
    _ = Velocity.collisionProduction μ p := by
      unfold Velocity.collisionProduction q
      have hhalfμ : AEMeasurable
          (fun z : V d × V d => ENNReal.ofReal ((1/2:ℝ) * q z)) (μ.prod μ) :=
        hhalf.mono_ac hμac
      have hμS : SFinite μ := by
        unfold μ Velocity.densityMeasure
        infer_instance
      have hformμ : AEMeasurable
          (fun z : V d × V d => ENNReal.ofReal ((1/2:ℝ) * form (arg z)))
          (μ.prod μ) := by
        simpa [q] using hhalfμ
      simpa [form, arg] using
        (@lintegral_prod (V d) (V d) _ _ μ μ hμS
          (fun z : V d × V d => ENNReal.ofReal ((1/2:ℝ) * form (arg z))) hformμ)

/-- For a smooth positive density, the classical logarithmic score realizes the closed production. -/
theorem smooth_collision (hd : 2 ≤ d) (hh : Admissible h)
    (hp : ∀ x, 0 < h x) (hs : ContDiff ℝ ∞ h) (hf : Dcl h ≠ ⊤) :
    collisionD h (fun x i => derivAt i (fun v => Real.log (h v)) x) = Dcl h := by
  let u : V d → ℝ := fun x => Real.log (h x)
  have hu : ContDiff ℝ ∞ u := hs.log (fun x => (hp x).ne')
  have hden : Velocity.densityOf u = h := by
    funext x
    simp [u, Velocity.densityOf, Real.exp_log (hp x)]
  have hden' : (fun x => Real.exp (u x)) = h := by
    funext x
    change Real.exp (Real.log (h x)) = h x
    exact Real.exp_log (hp x)
  have hmeasure : Velocity.law u = Velocity.densityMeasure h := by
    unfold Velocity.law Velocity.densityMeasure
    apply congrArg (fun f : V d → ℝ≥0∞ => volume.withDensity f)
    funext x
    exact congrArg ENNReal.ofReal (congrFun hden' x)
  have hρ : Velocity.Density (Velocity.densityOf u) := by
    rw [hden]
    exact ⟨hh.2.1, fun x => (hp x).le⟩
  have hslice : Velocity.JQHL.Slice h :=
    Landau.Paper.admissible_iff.mp (Article.admissible_iff.mp hh)
  have h₂ : Velocity.SecondMoments (Velocity.law u) := by
    rw [hmeasure]
    exact hslice.second
  have hFfinite : Velocity.closedF h ≠ ⊤ := by
    rw [← F_eq_closed hh, no_truncation hd hh]
    exact ENNReal.add_ne_top.mpr ⟨hf, ENNReal.ofReal_ne_top⟩
  have hFfinite' : Velocity.closedF (Velocity.densityOf u) ≠ ⊤ := by
    rw [hden]
    exact hFfinite
  have hclassic := hρ.classical_collision_eq hd h₂ hu hFfinite'
  rw [hmeasure, hden] at hclassic
  have hscore : Velocity.gradientOf u =
      (fun x i => derivAt i u x) := by
    funext x i
    change fderiv ℝ u x (fun j => if i = j then 1 else 0) =
      fderiv ℝ u x (Pi.single i 1)
    exact congrArg (fderiv ℝ u x) (Article.basis_eq i).symm
  have hpmeas : AEMeasurable (Velocity.gradientOf u) volume := by
    exact (continuous_pi fun i => (Velocity.smooth_D i hu).continuous).aemeasurable
  calc
    collisionD h (fun x i => derivAt i u x) =
        Velocity.collisionProduction (Velocity.densityMeasure h)
          (fun x i => derivAt i u x) :=
      collisionD_eq hh (hscore ▸ hpmeas)
    _ = Velocity.closedD h := by simpa only [hscore] using hclassic
    _ = Dcl h := (Dcl_eq_closed hh).symm

/-- A weak square-root gradient gives the same closed value through its weak score. -/
theorem weak_collision (hd : 2 ≤ d) (hh : Admissible h)
    (hρ : Velocity.Density h) (h₂ : Velocity.SecondMoments (Velocity.densityMeasure h))
    (hf : Dcl h ≠ ⊤) (G : V d → V d)
    (hg : Velocity.WeakGradient (Velocity.sqrtDensity h) G)
    (hp : AEMeasurable (Velocity.weakScore h G) volume) :
    collisionD h (Velocity.weakScore h G) = Dcl h := by
  have hFfinite : Velocity.closedF h ≠ ⊤ := by
    rw [← F_eq_closed hh, no_truncation hd hh]
    exact ENNReal.add_ne_top.mpr ⟨hf, ENNReal.ofReal_ne_top⟩
  have hc := hρ.collision_eq hd h₂ hFfinite hg
  calc
    collisionD h (Velocity.weakScore h G) =
        Velocity.collisionProduction (Velocity.densityMeasure h) (Velocity.weakScore h G) :=
      collisionD_eq hh hp
    _ = Velocity.closedD h := hc
    _ = Dcl h := (Dcl_eq_closed hh).symm

end
end Article
