module
public import Sharp.Pearl29Limit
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

open Landau.Velocity.LocalLimit Landau.Velocity.Atom Landau.Angular Landau.Sharp.Dual
open Glide
variable {k : Fin d} {n : ℕ} {g f z p q w : Space d → ℝ}
  {F P : ℕ → Space d → ℝ} {R : ℕ → Packet d} {μ : Measure (Space d)}
  {a b t u c r s L M K B : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} {Y : Ω → Space d}
  {V Z : Ω → ℝ}

theorem observed_pair (hy : MeasurePreserving Y π μ) (hq : MemLp q 2 μ)
    (hz : MemLp z 2 μ) (hv : MemLp V 2 π) :
    ((∫ v, V v*z (Y v) ∂π)-(∫ v, V v*q (Y v) ∂π))^2 ≤
      (∫ v, (V v)^2 ∂π)*(∫ x, (q x-z x)^2 ∂μ) := by
  have ha : MemLp (fun v => q (Y v)) 2 π := hq.comp_measurePreserving hy
  have hb : MemLp (fun v => z (Y v)) 2 π := hz.comp_measurePreserving hy
  have hu : Integrable (fun v => V v*z (Y v)) π := hv.integrable_mul hb
  have hw : Integrable (fun v => V v*q (Y v)) π := hv.integrable_mul ha
  have hd : MemLp (fun v => q (Y v)-z (Y v)) 2 π := ha.sub hb
  have hh : (∫ x, (q x-z x)^2 ∂μ) = ∫ v, (q (Y v)-z (Y v))^2 ∂π := by
    have hm : AEStronglyMeasurable (fun x => (q x-z x)^2) μ :=
      (hq.aestronglyMeasurable.sub hz.aestronglyMeasurable).pow 2
    rw [← hy.map_eq] at hm ⊢
    exact integral_map hy.measurable.aemeasurable hm
  rw [hh,← neg_sq,neg_sub,← integral_sub hw hu]
  simp only [← mul_sub]
  exact TiltMixed.pair_square hv hd

theorem signed_of_latent (hy : MeasurePreserving Y π μ) (hm : Chime.Moments μ)
    (hq : MemLp q 2 μ) (hv : MemLp V 2 π)
    (he : ∀ ⦃n f⦄, Poly (d:=d) n f →
      Tendsto (fun i => (R i).signed f) atTop (𝓝 (∫ v, V v*f (Y v) ∂π))) :
    Signed R μ q (∫ v, V v*q (Y v) ∂π) := by
  refine ⟨_,integral_nonneg (μ:=π) (fun v => sq_nonneg (V v)),?_⟩
  intro n z hz
  exact ⟨_,he hz,observed_pair hy hq (Lyre.poly_lp hm hz) hv⟩

#print axioms signed_of_latent

end Pearl
end
end Landau.Sharp
