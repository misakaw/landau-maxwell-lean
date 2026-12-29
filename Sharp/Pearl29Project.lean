module
public import Sharp.TestProjection
public import Mathlib.Analysis.InnerProductSpace.Dual
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Pearl
variable {d : ℕ}

open scoped RealInnerProductSpace
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {π : Measure Ω} {μ : Measure Ξ} {Y : Ω → Ξ}
  {V Z : Ω → ℝ} {f g q : Ξ → ℝ}

/-- Scalar L² projection onto an arbitrary observation, with an actual
function on the observation space. -/
structure Projects (π : Measure Ω) (μ : Measure Ξ)
    (Y : Ω → Ξ) (Z : Ω → ℝ) (q : Ξ → ℝ) : Prop where
  map : MeasurePreserving Y π μ
  prior : MemLp Z 2 π
  mem : MemLp q 2 μ
  pair : ∀ ⦃f : Ξ → ℝ⦄, MemLp f 2 μ →
    (∫ x, q x*f x ∂μ) = ∫ u, Z u*f (Y u) ∂π

theorem projects (hy : MeasurePreserving Y π μ) (hz : MemLp Z 2 π) :
    ∃ q, Projects π μ Y Z q := by
  let J : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 π := Lp.compMeasurePreservingₗᵢ ℝ Y hy
  let E := (InnerProductSpace.toDual ℝ (Lp ℝ 2 π) (hz.toLp Z)).comp J.toContinuousLinearMap
  let U := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm E
  refine ⟨U,hy,hz,Lp.memLp U,?_⟩
  intro f hf
  have hx : (Lp.memLp U).toLp _ = U := Lp.ext (Lp.memLp U).coeFn_toLp
  have ha : J (hf.toLp f) = (hf.comp_measurePreserving hy).toLp _ := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving _ hy).trans
      ((hy.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp).trans
        (hf.comp_measurePreserving hy).coeFn_toLp.symm)
  rw [(mean_inner (Lp.memLp U) hf).value,hx]
  change ⟪(InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm E,hf.toLp f⟫ = _
  rw [InnerProductSpace.toDual_symm_apply]
  change ⟪hz.toLp Z,J (hf.toLp f)⟫ = _
  rw [ha]
  exact (mean_inner hz (hf.comp_measurePreserving hy)).value.symm

theorem Projects.orthogonal (h : Projects π μ Y Z q) (hf : MemLp f 2 μ) :
    (∫ u, (Z u-q (Y u))*f (Y u) ∂π) = 0 := by
  have ha : Integrable (fun u => Z u*f (Y u)) π :=
    h.prior.integrable_mul (hf.comp_measurePreserving h.map)
  have hb : Integrable (fun u => q (Y u)*f (Y u)) π :=
    (h.mem.comp_measurePreserving h.map).integrable_mul (hf.comp_measurePreserving h.map)
  have he : (∫ x, q x*f x ∂μ) = ∫ u, q (Y u)*f (Y u) ∂π := by
    have hm : AEStronglyMeasurable (fun x => q x*f x) μ :=
      h.mem.aestronglyMeasurable.mul hf.aestronglyMeasurable
    rw [← h.map.map_eq] at hm ⊢
    exact integral_map h.map.measurable.aemeasurable hm
  simp only [sub_mul]
  rw [integral_sub ha hb,← he,h.pair hf,sub_self]

#print axioms projects
#print axioms Projects.orthogonal

end Pearl
end
end Landau.Sharp
