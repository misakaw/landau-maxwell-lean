module
public import Sharp.ScoreMom28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ScoreMom28
open AngleMix

/-- Integrability transport for the explicit affine Gaussian density. -/
theorem affineGaussianDensity_mul_integrable
    (L : Point2 ≃L[ℝ] Point2) (Y : Point2) (f : Point2 → ℝ)
    (hf : Integrable (fun z : Point2 => gauss (d := 2) 1 z * f (Y + L z))) :
    Integrable (fun x => affineGaussianDensity L Y x * f x) volume := by
  let e : Point2 ≃ₜ Point2 := L.toHomeomorph.trans (Homeomorph.addRight Y)
  let g : Point2 → ℝ := fun x => gauss (d := 2) 1 (L.symm (x - Y)) * f x
  have hdet : LinearMap.det L.toLinearEquiv.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det L.toLinearEquiv]
    exact Units.ne_zero _
  have hmap : Measure.map e volume = ENNReal.ofReal (affineGaussianJac L) • volume := by
    have hm : Measurable (fun z : Point2 => z + Y) := by fun_prop
    have hL : Measurable L.toLinearEquiv.toLinearMap := L.continuous.measurable
    have he : e = fun z : Point2 => L z + Y := by
      ext z
      rfl
    rw [he]
    change Measure.map ((fun z : Point2 => z + Y) ∘ L.toLinearEquiv.toLinearMap) volume = _
    rw [← Measure.map_map hm hL,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet,
      Measure.map_smul _ hm.aemeasurable,
      (measurePreserving_add_right volume Y).map_eq]
    simp [affineGaussianJac]
  have hcomp : Integrable (fun z : Point2 => g (e z)) volume := by
    refine hf.congr (ae_of_all _ fun z => ?_)
    simp [g, e, sub_eq_add_neg, add_comm, add_assoc,
      L.symm_apply_apply]
  have hgmap : Integrable g (Measure.map e volume) := by
    apply (e.measurableEmbedding.integrable_map_iff).2
    exact hcomp
  have hscale : Integrable g (ENNReal.ofReal (affineGaussianJac L) • volume) := by
    rw [← hmap]
    exact hgmap
  have hg : Integrable g volume :=
    (integrable_smul_measure (ENNReal.ofReal_pos.mpr (affineGaussianJac_pos L)).ne'
      ENNReal.ofReal_ne_top).mp hscale
  refine hg.const_mul (affineGaussianJac L) |>.congr (ae_of_all _ fun x => ?_)
  simp [g, affineGaussianDensity]
  ring

/-- Exact density/latent mean bridge, with integrability obtained from the
actual Gaussian pullback rather than assumed as a separate moment condition. -/
theorem mean_affineGaussianDensity_mul
    (L : Point2 ≃L[ℝ] Point2) (Y : Point2) (f : Point2 → ℝ) (a : ℝ)
    (hf : Integrable (fun z : Point2 => gauss (d := 2) 1 z * f (Y + L z)))
    (hval : (∫ z : Point2, gauss (d := 2) 1 z * f (Y + L z)) = a) :
    Mean volume a (fun x => affineGaussianDensity L Y x * f x) :=
  ⟨affineGaussianDensity_mul_integrable L Y f hf,
    (integral_affineGaussianDensity_mul L Y f).trans hval⟩

theorem mean_affineGaussianDensity_transport
    (L : Point2 ≃L[ℝ] Point2) (Y : Point2) (f : Point2 → ℝ) (a : ℝ)
    (h : Mean volume a (fun z : Point2 => gauss (d := 2) 1 z * f (Y + L z))) :
    Mean volume a (fun x => affineGaussianDensity L Y x * f x) := by
  apply mean_affineGaussianDensity_mul L Y f a
    (h.integrable.congr (ae_of_all _ fun z => by ring))
  simpa using h.value

def scoreCoefficient (L : Point2 ≃L[ℝ] Point2) (i : Fin 2) : Point2 :=
  L.symm (e i)

def physicalRowOne (L : Point2 ≃L[ℝ] Point2) : Point2 :=
  fun j => (L (e j)) 1

def physicalVarianceOne (L : Point2 ≃L[ℝ] Point2) : ℝ :=
  dot2 (physicalRowOne L) (physicalRowOne L)

theorem scoreComponent_latent (L : Point2 ≃L[ℝ] Point2) (Y z : Point2) (i : Fin 2) :
    (affineGaussianScore L Y (Y + L z)) i = dot2 (scoreCoefficient L i) z := by
  have h := affineGaussianScore_latent L Y (e i) z
  have hdot : dot2 (e i) (affineGaussianScore L Y (Y + L z)) =
      (affineGaussianScore L Y (Y + L z)) i := by
    simp [dot2, Landau.Velocity.e]
  rw [← hdot, h]
  rfl

theorem physicalRowOne_latent (L : Point2 ≃L[ℝ] Point2) (z : Point2) :
    (L z) 1 = dot2 (physicalRowOne L) z := by
  have h := congrFun (Landau.Velocity.expand_linear
    L.toLinearEquiv.toLinearMap z) (1 : Fin 2)
  calc
    (L z) 1 = ∑ j : Fin 2, z j * (L (e j)) 1 := by
      simpa [Pi.smul_apply, smul_eq_mul] using h.symm
    _ = dot2 (physicalRowOne L) z := by
      simp [dot2, physicalRowOne, Fin.sum_univ_two]
      ring

theorem physicalRowOne_scoreOne (L : Point2 ≃L[ℝ] Point2) :
    dot2 (physicalRowOne L) (scoreCoefficient L 1) = 1 := by
  have h := congrFun (Landau.Velocity.expand_linear
    L.toLinearEquiv.toLinearMap (L.symm (e (1 : Fin 2)))) (1 : Fin 2)
  calc
    dot2 (physicalRowOne L) (scoreCoefficient L 1) =
        ∑ j : Fin 2, (L.symm (e (1 : Fin 2))) j * (L (e j)) 1 := by
      simp [dot2, physicalRowOne, scoreCoefficient]
      ring
    _ = (L (L.symm (e (1 : Fin 2)))) 1 := by
      simpa [Pi.smul_apply, smul_eq_mul] using h
    _ = 1 := by simp [L.apply_symm_apply, Landau.Velocity.e]

def affineScoreMoments (L : Point2 ≃L[ℝ] Point2) (Y m : Point2)
    (B : Arc.Sym) : TiltMixed.Moments where
  hot := (scoreCovariance L).a
  cold := (scoreCovariance L).c
  first := Y 1
  second := (Y 1)^2 + physicalVarianceOne L
  score := Arc.Sym.form (scoreCovariance L) (m 0) (m 1) +
    scoreQuadraticVariance (scoreCovariance L) B

theorem affineGaussian_evaluates
    (L : Point2 ≃L[ℝ] Point2) (Y m : Point2) (B : Arc.Sym) :
    TiltMixed.Evaluates volume (affineGaussianDensity L Y)
      (fun x => affineGaussianScore L Y x 0)
      (fun x => affineGaussianScore L Y x 1) (fun x => x 1)
      (scoreQuadratic L Y m B) (affineScoreMoments L Y m B) := by
  let u : Point2 := scoreCoefficient L 0
  let v : Point2 := scoreCoefficient L 1
  let row : Point2 := physicalRowOne L
  let H : Arc.Sym := scoreCovariance L
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := mean_gauss 2 zero_lt_one
    have hp := mean_affineGaussianDensity_transport L Y (fun _ => 1) 1
      (h.congr (fun z => by simp))
    exact hp.congr (fun x => by simp)
  · have h := mean_linear_two u u
    have hpull : Mean volume (dot2 u u)
        (fun z : Point2 => gauss (d := 2) 1 z *
          (affineGaussianScore L Y (Y + L z) 0)^2) := by
      exact h.congr (fun z => by rw [scoreComponent_latent]; ring)
    have hphys := mean_affineGaussianDensity_transport L Y
      (fun x => (affineGaussianScore L Y x 0)^2) (dot2 u u) hpull
    simpa [affineScoreMoments, H, u, scoreCovariance, scoreCoefficient] using hphys
  · have h := mean_linear_two v v
    have hpull : Mean volume (dot2 v v)
        (fun z : Point2 => gauss (d := 2) 1 z *
          (affineGaussianScore L Y (Y + L z) 1)^2) := by
      exact h.congr (fun z => by rw [scoreComponent_latent]; ring)
    have hphys := mean_affineGaussianDensity_transport L Y
      (fun x => (affineGaussianScore L Y x 1)^2) (dot2 v v) hpull
    simpa [affineScoreMoments, H, v, scoreCovariance, scoreCoefficient] using hphys
  · have h := mean_linear_four u u u u
    have hpull : Mean volume (3*(dot2 u u)^2)
        (fun z : Point2 => gauss (d := 2) 1 z *
          (affineGaussianScore L Y (Y + L z) 0)^4) := by
      have hv : dot2 u u * dot2 u u + dot2 u u * dot2 u u +
          dot2 u u * dot2 u u = 3*(dot2 u u)^2 := by ring
      exact (h.change_value hv).congr (fun z => by rw [scoreComponent_latent]; ring)
    have hphys := mean_affineGaussianDensity_transport L Y
      (fun x => (affineGaussianScore L Y x 0)^4) (3*(dot2 u u)^2) hpull
    simpa [affineScoreMoments, H, u, scoreCovariance, scoreCoefficient] using hphys
  · have h := mean_linear_four v v v v
    have hv : dot2 v v * dot2 v v + dot2 v v * dot2 v v +
        dot2 v v * dot2 v v = 3*(dot2 v v)^2 := by ring
    have hpull : Mean volume (3*(dot2 v v)^2)
        (fun z : Point2 => gauss (d := 2) 1 z *
          (affineGaussianScore L Y (Y + L z) 1)^4) :=
      (h.change_value hv).congr (fun z => by rw [scoreComponent_latent]; ring)
    have hphys := mean_affineGaussianDensity_transport L Y
      (fun x => (affineGaussianScore L Y x 1)^4) (3*(dot2 v v)^2) hpull
    simpa [affineScoreMoments, H, v, scoreCovariance, scoreCoefficient] using hphys
  · have h0 := mean_linear_one v
    have h1 := mean_linear_two row v
    have hmix := (h0.scale (Y 1)).add h1
    have hpull : Mean volume 1
        (fun z : Point2 => gauss (d := 2) 1 z *
          ((Y + L z) 1 * affineGaussianScore L Y (Y + L z) 1)) := by
      have hv : Y 1 * 0 + dot2 row v = 1 := by
        change Y 1 * 0 + dot2 (physicalRowOne L) (scoreCoefficient L 1) = 1
        rw [physicalRowOne_scoreOne]
        ring
      exact (hmix.change_value hv).congr (fun z => by
        rw [show (Y + L z) 1 = Y 1 + (L z) 1 by rfl,
          physicalRowOne_latent, scoreComponent_latent]
        ring)
    exact mean_affineGaussianDensity_transport L Y
      (fun x => x 1 * affineGaussianScore L Y x 1) 1 hpull
  · have h := mean_linear_one row
    have hpull : Mean volume (Y 1)
        (fun z : Point2 => gauss (d := 2) 1 z * (Y + L z) 1) := by
      have hv : Y 1 * 1 + 0 = Y 1 := by ring
      exact ((mean_gauss 2 zero_lt_one).scale (Y 1)).add h |>.change_value hv |>.congr
        (fun z => by
          rw [show (Y + L z) 1 = Y 1 + (L z) 1 by rfl, physicalRowOne_latent]
          ring)
    exact mean_affineGaussianDensity_transport L Y (fun x => x 1) (Y 1) hpull
  · have h0 := mean_gauss 2 zero_lt_one
    have h1 := mean_linear_one row
    have h2 := mean_linear_two row row
    have hsum := ((h0.scale ((Y 1)^2)).add (h1.scale (2*(Y 1)))).add h2
    have hpull : Mean volume ((Y 1)^2 + physicalVarianceOne L)
        (fun z : Point2 => gauss (d := 2) 1 z * (Y + L z) 1 ^ 2) := by
      have hv : (Y 1)^2*1 + 2*(Y 1)*0 + dot2 row row =
          (Y 1)^2 + physicalVarianceOne L := by simp [physicalVarianceOne, row]
      exact (hsum.change_value hv).congr (fun z => by
        rw [show (Y + L z) 1 = Y 1 + (L z) 1 by rfl, physicalRowOne_latent]
        ring)
    exact mean_affineGaussianDensity_transport L Y (fun x => x 1 ^ 2)
      ((Y 1)^2 + physicalVarianceOne L) hpull
  · have h := mean_standardQuadraticScore_sq u v m B
    have hpull : Mean volume
        (Arc.Sym.form H (m 0) (m 1) + scoreQuadraticVariance H B)
        (fun z : Point2 => gauss (d := 2) 1 z *
          scoreQuadratic L Y m B (Y + L z)^2) := by
      exact h.congr (fun z => by
        have h0 := scoreComponent_latent L Y z (0 : Fin 2)
        have h1 := scoreComponent_latent L Y z (1 : Fin 2)
        simp [scoreQuadratic, standardQuadraticScore, scoreCovariance,
          covarianceOfLinearScores, u, v, dot2, scoreCoefficient,
          Fin.sum_univ_two, h0, h1]
        ring)
    exact mean_affineGaussianDensity_transport L Y
      (scoreQuadratic L Y m B ^ 2)
      (Arc.Sym.form H (m 0) (m 1) + scoreQuadraticVariance H B) hpull

end ScoreMom28
end
end Landau.Sharp
