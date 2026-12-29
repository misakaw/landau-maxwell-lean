module
public import Sharp.LogSupport29Source
public import Sharp.TangentEntropy28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LogSupport
variable {d : ℕ}

open Landau.Velocity.LocalLimit Landau.Velocity.Walk Landau.Dynamics Landau.Velocity.Atom
open scoped NNReal
variable {q : ℕ} {k : Fin (q+1)} {A B c : ℝ} {g : Space q → ℝ}
  {ρ : Space q × ℝ → ℝ} {μ : Measure (Space (q+1))}
  {v x : Space (q+1)}

def pullback (k : Fin (q+1)) (A B : ℝ) (g : Space q → ℝ) (ρ : Space q × ℝ → ℝ)
    (x : Space (q+1)) :=
  ρ (Moving.shear k A B g x)/(A^q*B)

theorem of_shear [IsProbabilityMeasure μ]
    (ha : 0 < A) (hb : 0 < B) (hg : Measurable g)
    (hm : Measurable ρ) (hp : ∀ y, 0 < ρ y)
    (h : μ.map (Moving.shear k A B g) = volume.withDensity (fun y => ENNReal.ofReal (ρ y)))
    (hf : Integrable (fun y => ρ y*Real.log (ρ y)) volume) :
    Source μ (pullback k A B g ρ) := by
  have hc : 0 < A^q*B := by positivity
  have hpos (x : Space (q+1)) : 0 < pullback k A B g ρ x := div_pos (hp _) hc
  obtain ⟨hd,he⟩ := canonical_density (Moving.shear_source_ac ha hb hg h)
  have heq : canonicalDensity μ =ᵐ[volume] pullback k A B g ρ := by
    filter_upwards [Moving.shear_pullback_density ha hb hg hm (fun y => (hp y).le) h] with x hx
    rw [pullback,eq_div_iff hc.ne',mul_comm]
    exact hx.symm
  refine ⟨⟨hd.integrable.congr heq,fun x => (hpos x).le⟩,he.trans ?_,hpos,?_⟩
  · apply withDensity_congr_ae
    filter_upwards [heq] with x hx
    exact congrArg ENNReal.ofReal hx
  have hi : Integrable (fun y => Real.log (ρ y))
      (volume.withDensity (fun y => ENNReal.ofReal (ρ y))) := by
    apply (integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
      (ae_of_all volume fun _ => ENNReal.ofReal_lt_top)).mpr
    simpa only [ENNReal.toReal_ofReal (hp _).le,smul_eq_mul] using hf
  have ht : MeasurePreserving (Moving.shear k A B g) μ
      (volume.withDensity (fun y => ENNReal.ofReal (ρ y))) :=
    ⟨(Moving.shearEquiv k A B g hg ha.ne' hb.ne').measurable,h⟩
  exact ((ht.integrable_comp_of_integrable hi).sub (integrable_const (Real.log (A^q*B)))).congr
    (ae_of_all _ fun x => (Real.log_div (hp _).ne' hc.ne').symm)

open Tangent (width correction offset floorVar)

def density (σ : ℝ → ℝ → Measure ℝ) (k : Fin (q+1)) (c : ℝ) (v : Space (q+1)) :=
  pullback k (Real.sqrt (Tangent.width q (v k))) (Tangent.height q) (correction k v 1)
    (jointDensity (spectralDensity σ (floorVar q c)) (offset k v))

theorem source (hq : 0 < q) (hc : 0 ≤ c) {σ : ℝ → ℝ → Measure ℝ}
    (hs : SpectralFamily q σ) (k : Fin (q+1)) (v : Space (q+1)) :
    Source (Moving.tangent k c v) (density σ k c v) := by
  have hm := spectral_densities hs (Tangent.floorVar_pos hq hc).ne'
  have he := Tangent.spectral_terminal hq hc k v hs
  rw [← Tangent.shear_eq] at he
  exact of_shear (Real.sqrt_pos.mpr (Tangent.width_pos hq _)) (Tangent.height_pos hq)
    (Tangent.correction_cont _ _ _).measurable (jointDensity_meas hm _) (jointDensity_pos hm _)
    he (joint_finite hm _)

#print axioms source

end LogSupport
end
end Landau.Sharp
