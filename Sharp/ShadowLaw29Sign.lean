module
public import Sharp.ShadowLaw29Displace
public import Sharp.ShadowLaw29Rays
public import Sharp.LogSupport29Shear
public import Sharp.LogSupport29Parts
public import Sharp.LogSupport29Sign
public import Sharp.FrameLaw29Limit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ShadowLaw
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Tangent (base side)
open scoped Matrix BigOperators
variable {q : ℕ} {k i j : Fin (q+1)} {n N : ℕ}
    {r s t b l h θ : ℝ} {x u z v : Space (q+1)}
open Landau.Sharp.Tangent (left proc localStep)
variable {g : Grid 1} {H : ℕ → Grid 1}
open Increment (drivers pack State)
variable (E : Experiment (q+1))
open Vista (hotAt coldAt Strip)
open Reference (coefficient)
variable {T δ w : ℝ} {G : ℕ → Grid T} {p : Space (q+1) → ℝ}
variable {K : ℝ} {f : Space (q+1) → ℝ}

def Support (k : Fin (q+1)) (x : Space (q+1)) (T δ K : ℝ) (f p : Space (q+1) → ℝ) :=
  LogSupport.Axis (Moving.tangent k (2*(δ/scale T)) (initial k x T δ)) (finer k x T δ)
    k (hotScale q) K (unscale k (initial k x T δ) (coldAt δ T k x) 1) f p

theorem raw_law (k : Fin (q+1)) (c : ℝ) (v : Space (q+1)) :
    MeasurePreserving (proc E k c v 1) E.P (Moving.tangent k c v) :=
  ⟨Tangent.proc_meas E _ _ _ 1,Tangent.terminal_law E _ _ _⟩

theorem signed (he : E.ContinuousPaths) (hu : Strip (q+1) T δ w)
    (ha : Support k x T δ K f p) :
    (∫ u, tilt E k x T u*p (observed E k x T δ u) ∂E.P) ≤ 0 := by
  have hd := hu.dim
  have hq : 0 < q := by omega
  have hl := (Hinge.relative_mem hu.time (Ioc_subset_Icc_self hu.range)).1
  have hc : 0 ≤ 2*(δ/scale T) := by positivity
  have hz : MemLp (tilt E k x T) 2 E.P := signal_lp E he hq _ _
  unfold Support at ha
  refine ha.sign (raw_law E k _ _) hz ?_
  intro t ht
  obtain ⟨σ,hσ⟩ := spectral_existence q
  let z := coefficient (q+1) T • x
  let v := input k (hotAt δ T k x) (coldAt δ T k x+t • Shift.off k z)
  exact ⟨_,_,_,LogSupport.source hq hc hσ k v,raw_law E k _ _,
    raw_shift E he hq k _ _ t z _ (cold_zero δ T k x),shift_order hu k x ht.le⟩

theorem limit (he : E.ContinuousPaths) (hu : Strip (q+1) T δ w)
    (ha : Support k x T δ K f p)
    (hm : Chime.Moments (finer k x T δ)) (hl : Lyre.Light (finer k x T δ))
    (hp : FrameLaw.Prediction T k x (finer k x T δ) p) :
    Beryl.Limit k x T δ := by
  have hd := hu.dim
  have hq : 0 < q := by omega
  have hz : MemLp (tilt E k x T) 2 E.P := signal_lp E he hq _ _
  exact FrameLaw.limit hu (observed_law E k x T δ) hm hl (LogSupport.Axis.score ha hm) hz
    (signed E he hu ha) (fun _ hg => tests E he hu hg.2 k x) hp

#print axioms signed
#print axioms limit

end ShadowLaw
end
end Landau.Sharp
