module
public import Sharp.Pearl29Dual
public import Sharp.Pearl29Common
public import Sharp.Pearl29Parts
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

theorem test_limit (h : Vane.Caps R k 1 L)
    (ho : Chime.Converges (fun i => (R i).prob) μ)
    (hz : Poly n z) (he : ∀ᶠ i in atTop, Bound (loss (R i).density ((R i).score k) z) r) :
    Residual μ k z r := by
  obtain ⟨B,hb⟩ := h
  intro m f hf
  refine le_of_tendsto_of_tendsto (((ho (hf.dx k)).add (ho (hz.mul hf))).pow 2)
    ((ho (hf.pow 2)).const_mul r) ?_
  filter_upwards [hb,he] with i hi hl
  exact test_error hi hf hz hl

theorem simultaneous [IsProbabilityMeasure μ] (hd : 2 ≤ d)
    (hc : Lyre.Determinate d) (hm : Chime.Moments μ) (ht : Lyre.Light μ)
    (h : Vane.Caps R k 1 L) (ho : Chime.Converges (fun i => (R i).prob) μ)
    (hw : Weak R μ) (hs : Score μ k q) (ha : 0 < a) :
    ∃ n z, Poly n z ∧ (∫ x, (q x-z x)^2 ∂μ) ≤ a ∧
      ∀ᶠ i in atTop, ((R i).cost k-(R i).signed z)^2 ≤ L*a := by
  obtain ⟨n,z,hz,he⟩ := common hd hc hm ht h ho hw ha
  have hq := hs.close hc hm ht hz ha.le (test_limit h ho hz he)
  obtain ⟨M,hM⟩ := four h ho hz
  obtain ⟨B,hb⟩ := h
  refine ⟨n,z,hz,hq,?_⟩
  filter_upwards [hM,hb,he] with i hi hu hv
  obtain ⟨_,hl⟩ := hu.some_bound
  exact hl.error hz.smooth.continuous hi hv

#print axioms simultaneous

end Pearl
end
end Landau.Sharp
