module
public import Sharp.ScoreChart29Lower
public import Sharp.ShadowLaw29Sign
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ScoreChart
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open ShadowLaw (unscale coldScale hotScale coldScale_pos hotScale_pos input)
open Tangent (side)
open scoped Matrix BigOperators NNReal
variable {q : ℕ} {k i : Fin (q+1)} {x v y : Space (q+1)}
  {z w : Space q} {a b c l s t : ℝ}
open Tangent (offset first last floorVar)
variable {Ω : Type*} [MeasurableSpace Ω] (E : PinForm.Ensemble Ω q)
  {m : ℝ≥0} {σ : ℝ → ℝ → Measure ℝ} {ν : Measure (Space (q+1))}
open ShadowLaw (initial finer)
open Vista (hotAt coldAt Strip)
variable {T δ r : ℝ}

def fine (k : Fin (q+1)) (x : Space (q+1)) (T δ : ℝ) :=
  score E k (floorVar q (2*(δ/scale T))) (initial k x T δ) (coldAt δ T k x)

theorem support (hu : Strip (q+1) T δ r) (hσ : SpectralFamily q σ)
    (hm : Chime.Moments (finer k x T δ)) :
    ShadowLaw.Support k x T δ
      (dilation q^2/(2*(floorVar q (2*(δ/scale T)):ℝ)))
      (LogSupport.density σ k (2*(δ/scale T)) (initial k x T δ)) (fine E k x T δ) := by
  have hd := hu.dim
  have hq : 0 < q := by omega
  have hl := (Hinge.relative_mem hu.time (Ioc_subset_Icc_self hu.range)).1
  have hc : 0 ≤ 2*(δ/scale T) := by positivity
  have hh : 0 < (floorVar q (2*(δ/scale T)):ℝ) := Tangent.floorVar_pos hq hc
  exact ⟨LogSupport.source hq hc hσ _ _,ShadowLaw.preserved k _ _ _,
    moves hq k _ _,score_lp E hm hh k _ _,
    fun y t => log_lower E hq hc hσ k (hotAt δ T k x) (coldAt δ T k x) y t⟩

theorem properties (F : Experiment (q+1)) (he : F.ContinuousPaths)
    (hu : Strip (q+1) T δ r) (hm : Chime.Moments (finer k x T δ)) :
    Pearl.Score (finer k x T δ) k (fine E k x T δ) ∧
      (∫ o, ShadowLaw.tilt F k x T o * fine E k x T δ (ShadowLaw.observed F k x T δ o)
        ∂F.P) ≤ 0 := by
  obtain ⟨σ,hσ⟩ := spectral_existence q
  have hs := support E hu hσ hm
  exact ⟨LogSupport.Axis.score hs hm,ShadowLaw.signed F he hu hs⟩

theorem of_prediction (hu : Strip (q+1) T δ r)
    (hm : Chime.Moments (finer k x T δ)) (hl : Lyre.Light (finer k x T δ))
    (hp : FrameLaw.Prediction T k x (finer k x T δ) (fine E k x T δ)) :
    Beryl.Limit k x T δ := by
  obtain ⟨σ,hσ⟩ := spectral_existence q
  have hd := hu.dim
  obtain ⟨F,he,_,_⟩ := universal_realization (show 2 ≤ q+1 by omega)
  exact ShadowLaw.limit F he hu (support E hu hσ hm) hm hl hp

#print axioms support
#print axioms properties
#print axioms of_prediction

end ScoreChart
end
end Landau.Sharp
