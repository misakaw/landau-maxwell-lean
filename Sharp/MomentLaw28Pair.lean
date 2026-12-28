module
public import Sharp.MomentLaw28Bound
public import Sharp.MomentLaw28Poly
@[expose] public section

namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Atom MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option linter.style.haveILetI false

namespace Dual

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d}

/-- A polynomial times the squared radius is dominated by the Lyapunov weight. -/
theorem Poly.r2_mul_abs_le_exp {n : ℕ} {f : Space d → ℝ} (hf : Poly n f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, r2 x * |f x| ≤ C * Real.exp ((1/4:ℝ)*r2 x) := by
  obtain ⟨A,hA,hAg⟩ := hf.growthBound
  let δ : ℝ := 1/(16*((n:ℝ)+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδle : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_iff₀ (by positivity : 0 < 16*((n:ℝ)+1))]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hδinv : 1 ≤ δ⁻¹ := by
    calc
      1 = δ*δ⁻¹ := (mul_inv_cancel₀ hδ.ne').symm
      _ ≤ 1*δ⁻¹ := mul_le_mul_of_nonneg_right hδle (inv_nonneg.mpr hδ.le)
      _ = δ⁻¹ := by ring
  have hnδ : (n:ℝ)*δ ≤ 1/16 := by
    dsimp [δ]
    rw [one_div]
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨8*A*δ⁻¹^n,
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hA)
      (pow_nonneg (inv_nonneg.mpr hδ.le) n),fun x => ?_⟩
  have hAg' (x : Space d) : |f x| ≤ A*(1+r2 x)^n := by
    simpa [Real.norm_eq_abs] using hAg x
  have hr : 0 ≤ r2 x := r2_nonneg x
  have hbase : 1+r2 x ≤ δ⁻¹*Real.exp (δ*r2 x) := by
    have he := Real.add_one_le_exp (δ*r2 x)
    have hmul := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hδ.le)
    calc
      1+r2 x ≤ δ⁻¹+r2 x := by nlinarith [hδinv]
      _ = δ⁻¹*(δ*r2 x)+δ⁻¹*1 := by field_simp [hδ.ne']; ring
      _ ≤ δ⁻¹*Real.exp (δ*r2 x) := by simpa [mul_add] using hmul
  have hpow : (1+r2 x)^n ≤ δ⁻¹^n*Real.exp (((n:ℝ)*δ)*r2 x) := by
    calc
      (1+r2 x)^n ≤ (δ⁻¹*Real.exp (δ*r2 x))^n :=
        pow_le_pow_left₀ (by positivity) hbase n
      _ = δ⁻¹^n*Real.exp (((n:ℝ)*δ)*r2 x) := by
        rw [mul_pow,← Real.exp_natCast_mul]
        congr 1
        ring
  have hexp : Real.exp (((n:ℝ)*δ)*r2 x) ≤ Real.exp ((1/16:ℝ)*r2 x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hnδ hr)
  have hs : r2 x ≤ 8*Real.exp ((1/8:ℝ)*r2 x) := by
    have he := Real.add_one_le_exp ((1/8:ℝ)*r2 x)
    have hepos := Real.exp_pos ((1/8:ℝ)*r2 x)
    nlinarith
  calc
    r2 x*|f x| ≤ r2 x*(A*(1+r2 x)^n) :=
      mul_le_mul_of_nonneg_left (hAg' x) hr
    _ ≤ r2 x*(A*(δ⁻¹^n*Real.exp ((1/16:ℝ)*r2 x))) := by
      apply mul_le_mul_of_nonneg_left _ hr
      exact mul_le_mul_of_nonneg_left (hpow.trans (by
        have h := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ δ⁻¹^n)
        nlinarith)) hA
    _ ≤ (8*A*δ⁻¹^n)*Real.exp ((1/4:ℝ)*r2 x) := by
      have hstep : r2 x*(A*(δ⁻¹^n*Real.exp ((1/16:ℝ)*r2 x))) ≤
          (8*A*δ⁻¹^n)*Real.exp ((3/16:ℝ)*r2 x) := by
        calc
          _ ≤ (8*Real.exp ((1/8:ℝ)*r2 x)) *
              (A*(δ⁻¹^n*Real.exp ((1/16:ℝ)*r2 x))) :=
            mul_le_mul_of_nonneg_right hs (by positivity)
          _ = (8*A*δ⁻¹^n) *
              (Real.exp ((1/8:ℝ)*r2 x) * Real.exp ((1/16:ℝ)*r2 x)) := by ring
          _ = (8*A*δ⁻¹^n)*Real.exp (((1/8:ℝ)*r2 x)+((1/16:ℝ)*r2 x)) := by
            rw [Real.exp_add]
          _ = (8*A*δ⁻¹^n)*Real.exp ((3/16:ℝ)*r2 x) := by congr 2; ring
      exact hstep.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hr]))
        (by positivity))

variable [NeZero d]

/-- Uniform cutoff error for a polynomial pairing. -/
theorem polyPairing_cut_error {n : ℕ} {f : Space d → ℝ} (hf : Poly n f)
    (C : ℝ) (hC : 0 ≤ C)
    (hdom : ∀ x, r2 x*|f x| ≤ C*Real.exp ((1/4:ℝ)*r2 x))
    (hd : 2 ≤ d) (hμ : Standard μ) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    dist (pairing (tagLaw μ z 1 t) f)
      (pairing (tagLaw μ z 1 t) (fun x => cut N x*f x)) ≤
        Landau.Velocity.scale N * C *
          (Real.exp ((d:ℝ)*t) * Real.exp ((1/4:ℝ)*r2 z)) := by
  let ν := tagLaw μ z 1 t
  have hp : IsProbabilityMeasure ν := HighLaw28.tagLaw_linear hd μ z hμ |>.prob t ht
  letI : IsProbabilityMeasure ν := hp
  let hfi : Integrable f ν := hf.tagLaw_integrable hd hμ ht
  have hcutC : Continuous (fun x : Space d => cut N x*f x) :=
    (smooth_cut N).continuous.mul hf.smooth.continuous
  have hcutK : HasCompactSupport (fun x : Space d => cut N x*f x) :=
    (cut_compact N).mul_right
  have hcut : Integrable (fun x : Space d => cut N x*f x) ν :=
    hcutC.integrable_of_hasCompactSupport hcutK
  have hrem : Integrable (fun x : Space d => (1-cut N x)*f x) ν := by
    have h := hfi.sub hcut
    have heq : (fun x : Space d => (1-cut N x)*f x) =
        (fun x => f x-cut N x*f x) := by funext x; ring
    rw [heq]
    exact h
  have hExp : Integrable (fun x : Space d => Real.exp ((1/4:ℝ)*r2 x)) ν :=
    MomentLaw28.expSquare_integrable hd hμ ht
  have hExpBound : ∫ x, Real.exp ((1/4:ℝ)*r2 x) ∂ν ≤
      Real.exp ((d:ℝ)*t)*Real.exp ((1/4:ℝ)*r2 z) := by
    simpa [ν] using (MomentLaw28.expSquare_integral_le (μ := μ) (z := z) hd hμ ht)
  have hpoint (x : Space d) :
      ‖(1-cut N x)*f x‖ ≤ (Landau.Velocity.scale N*C)*Real.exp ((1/4:ℝ)*r2 x) := by
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    have hcut := one_sub_cut N x
    calc
      |1-cut N x| * |f x| ≤ (Landau.Velocity.scale N*r2 x)*|f x| :=
        mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hcut)
          (abs_nonneg _)
      _ = Landau.Velocity.scale N*(r2 x*|f x|) := by ring
      _ ≤ Landau.Velocity.scale N*(C*Real.exp ((1/4:ℝ)*r2 x)) :=
        mul_le_mul_of_nonneg_left (hdom x) (scale_pos N).le
      _ = (Landau.Velocity.scale N*C)*Real.exp ((1/4:ℝ)*r2 x) := by ring
  rw [dist_eq_norm,pairing,pairing,← integral_sub hfi hcut]
  have hrewrite : (fun x : Space d => f x-cut N x*f x) =
      (fun x => (1-cut N x)*f x) := by funext x; ring
  rw [hrewrite]
  calc
    ‖∫ x, (1-cut N x)*f x ∂ν‖ ≤ ∫ x, ‖(1-cut N x)*f x‖ ∂ν :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, (Landau.Velocity.scale N*C)*Real.exp ((1/4:ℝ)*r2 x) ∂ν :=
      integral_mono_ae hrem.norm (hExp.const_mul (Landau.Velocity.scale N*C))
        (ae_of_all _ hpoint)
    _ = (Landau.Velocity.scale N*C)*∫ x, Real.exp ((1/4:ℝ)*r2 x) ∂ν := by
      rw [integral_const_mul]
    _ ≤ Landau.Velocity.scale N*C*(Real.exp ((d:ℝ)*t)*Real.exp ((1/4:ℝ)*r2 z)) :=
      mul_le_mul_of_nonneg_left hExpBound (mul_nonneg (scale_pos N).le hC)

/-- Polynomial pairings of the actual law are continuous from time zero. -/
theorem Poly.tagLaw_pairing_continuous {n : ℕ} {f : Space d → ℝ} (hf : Poly n f)
    (hd : 2 ≤ d) (hμ : Standard μ) :
    ContinuousOn (fun t => pairing (tagLaw μ z 1 t) f) (Ici (0:ℝ)) := by
  have hlin := HighLaw28.tagLaw_linear hd μ z hμ
  obtain ⟨C,hC,hdom⟩ := hf.r2_mul_abs_le_exp
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B : ℝ := Real.exp ((d:ℝ)*(t+1))*Real.exp ((1/4:ℝ)*r2 z)
  let D : ℝ := C*B
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 ≤ D := mul_nonneg hC hB.le
  let η : ℝ := ε/(8*(D+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hscale : Tendsto (fun N : ℕ => Landau.Velocity.scale N) atTop (𝓝 0) :=
    Landau.Velocity.scale_tendsto
  obtain ⟨N : ℕ,hN⟩ := (hscale.eventually (Iio_mem_nhds hη)).exists
  have htailBound (s : ℝ) (hs : 0 ≤ s) (hsB : s ≤ t+1) :
      dist (pairing (tagLaw μ z 1 s) f)
        (pairing (tagLaw μ z 1 s) (fun x => cut N x*f x)) ≤
        Landau.Velocity.scale N*D := by
    have hbase := polyPairing_cut_error (z := z) hf C hC hdom hd hμ hs N
    have htime : Real.exp ((d:ℝ)*s) ≤ Real.exp ((d:ℝ)*(t+1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsB (by exact_mod_cast (Nat.zero_le d)))
    have hprod :
        Real.exp ((d:ℝ)*s)*Real.exp ((1/4:ℝ)*r2 z) ≤ B := by
      dsimp [B]
      exact mul_le_mul_of_nonneg_right htime (Real.exp_pos _).le
    calc
      _ ≤ Landau.Velocity.scale N*C*
          (Real.exp ((d:ℝ)*s)*Real.exp ((1/4:ℝ)*r2 z)) := hbase
      _ ≤ Landau.Velocity.scale N*D := by
        dsimp [D]
        calc
          Landau.Velocity.scale N*C*(Real.exp ((d:ℝ)*s)*Real.exp ((1/4:ℝ)*r2 z)) ≤
              Landau.Velocity.scale N*C*B :=
            mul_le_mul_of_nonneg_left hprod (mul_nonneg (scale_pos N).le hC)
          _ = Landau.Velocity.scale N*(C*B) := by ring
  have hN' : Landau.Velocity.scale N * D < ε/8 := by
    have hNpos : 0 ≤ Landau.Velocity.scale N := (scale_pos N).le
    have hNsmall : Landau.Velocity.scale N < ε/(8*(D+1)) := by simpa [η] using hN
    have hDle : D ≤ D+1 := by linarith
    have hbound : Landau.Velocity.scale N*D ≤ Landau.Velocity.scale N*(D+1) :=
      mul_le_mul_of_nonneg_left hDle hNpos
    have hmul := mul_lt_mul_of_pos_right hNsmall (by positivity : 0 < D+1)
    have heq : ε/(8*(D+1))*(D+1) = ε/8 := by field_simp
    exact hbound.trans_lt (hmul.trans_eq heq)
  have hcut : ContinuousOn
      (fun s => pairing (tagLaw μ z 1 s) (fun x => cut N x*f x)) (Ici (0:ℝ)) := by
    apply hlin.cont
    · exact ((smooth_cut N).continuous.mul hf.smooth.continuous)
    · exact (cut_compact N).mul_right
  have hnearCut : ∀ᶠ s in 𝓝[Ici (0:ℝ)] t,
      dist (pairing (tagLaw μ z 1 s) (fun x => cut N x*f x))
        (pairing (tagLaw μ z 1 t) (fun x => cut N x*f x)) < ε/2 :=
    Metric.tendsto_nhds.mp (hcut t ht) (ε/2) (by positivity)
  have hnearTime : ∀ᶠ s in 𝓝[Ici (0:ℝ)] t, s < t+1 := by
    have hglobal : ∀ᶠ s in 𝓝 t, s < t+1 :=
      Iio_mem_nhds (by linarith : t < t+1)
    exact hglobal.filter_mono nhdsWithin_le_nhds
  filter_upwards [hnearCut,hnearTime,self_mem_nhdsWithin] with s hsCut hsTime hs
  have hs0 : 0 ≤ s := by simpa using hs
  have htailS := htailBound s hs0 (le_of_lt hsTime)
  have htailT := htailBound t ht (by linarith)
  have htri : dist (pairing (tagLaw μ z 1 s) f) (pairing (tagLaw μ z 1 t) f) ≤
      dist (pairing (tagLaw μ z 1 s) f)
        (pairing (tagLaw μ z 1 s) (fun x => cut N x*f x)) +
      dist (pairing (tagLaw μ z 1 s) (fun x => cut N x*f x))
        (pairing (tagLaw μ z 1 t) (fun x => cut N x*f x)) +
      dist (pairing (tagLaw μ z 1 t) (fun x => cut N x*f x))
        (pairing (tagLaw μ z 1 t) f) := by
    exact dist_triangle4 _ _ _ _
  calc
    dist (pairing (tagLaw μ z 1 s) f) (pairing (tagLaw μ z 1 t) f) ≤ _ := htri
    _ ≤ Landau.Velocity.scale N*D + ε/2 + Landau.Velocity.scale N*D := by
      have hsErr := htailS
      have htErr : dist (pairing (tagLaw μ z 1 t) (fun x => cut N x*f x))
          (pairing (tagLaw μ z 1 t) f) ≤ Landau.Velocity.scale N*D := by
        rw [dist_comm]
        exact htailT
      exact add_le_add (add_le_add hsErr hsCut.le) htErr
    _ < ε := by
      have htwo : Landau.Velocity.scale N*D + Landau.Velocity.scale N*D < ε/4 := by
        nlinarith [hN',hε]
      nlinarith [hsCut,hε,htwo]

end Dual
end
end Landau.Sharp
