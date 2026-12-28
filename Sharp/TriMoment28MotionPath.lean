module
public import Sharp.TriMoment28Smooth
public import Sharp.TriMoment28Sample
public import Sharp.TriMoment28Align
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation

variable {N : ℕ} {s : ℝ} {F : ℝ → ℝ}

theorem turnX_cont (hF : ContinuousAt F s) (p r : ℝ) :
    ContinuousAt (fun u => turnX (F u) p r) s :=
  ((Real.continuous_cos.continuousAt.comp hF).mul continuousAt_const).sub ((Real.continuous_sin.continuousAt.comp hF).mul continuousAt_const)

theorem turnY_cont (hF : ContinuousAt F s) (p r : ℝ) :
    ContinuousAt (fun u => turnY (F u) p r) s :=
  ((Real.continuous_sin.continuousAt.comp hF).mul continuousAt_const).add ((Real.continuous_cos.continuousAt.comp hF).mul continuousAt_const)

theorem vect_cont (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N) (hF : ContinuousAt F s)
    (p r : ℝ) (σ : Pattern N) (j : Fin 3) :
    ContinuousAt (fun u => turned (root u) N p r (F u) σ j) s :=
  ((turnX_cont hF p r).mul (speed_side hs hn σ (show 1 < 3 by decide) j).continuousAt).add
    ((turnY_cont hF p r).mul (speed_side hs hn σ (show 2 < 3 by decide) j).continuousAt)

theorem moving_cont (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N) (hF : ContinuousAt F s)
    (a p r d : ℝ) (σ : Pattern N) (j : Fin 3) :
    ContinuousAt (fun u => moving (root u) N a p r (F u) d σ j) s := by
  have hc := turnX_cont hF p r
  have ht := turnY_cont hF p r
  have h₁ := speed_side hs hn σ (show 1 < 3 by decide) j
  have h₂ := speed_side hs hn σ (show 2 < 3 by decide) j
  have hp := (hc.mul (ray_rate_cont hs hn σ (show 1 < 3 by decide) j)).add
    (ht.mul (ray_rate_cont hs hn σ (show 2 < 3 by decide) j))
  have hz := (ht.neg.mul h₁.continuousAt).add (hc.mul h₂.continuousAt)
  exact ((continuousAt_const.mul (rate0_cont hs hn σ j)).add hp).add (continuousAt_const.mul hz)

theorem direct_cont (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N) (hF : ContinuousAt F s)
    (p r : ℝ) (σ : Pattern N) :
    ContinuousAt (fun u => directTest (root u) N p r (F u) σ 0) s := by
  have hp := ((turnX_cont hF p r).mul (ray_rate_cont hs hn σ (show 1 < 3 by decide) 0)).add
    ((turnY_cont hF p r).mul (ray_rate_cont hs hn σ (show 2 < 3 by decide) 0))
  simp only [directTest,direct_split]
  exact hp.add ((vect_cont hs hn hF p r σ 0).div_const 2)

theorem position_cont (hq : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N) (hF : ContinuousAt F s)
    (a p r : ℝ) (σ : Pattern N) (j : Fin 3) :
    ContinuousAt (fun u => position (root u) N a p r (F u) σ j) s :=
  (continuousAt_const.mul (speed_hot hq hn σ j).continuousAt).add
    (vect_cont hq hn hF p r σ j)

def hotRateValue (q : ℝ) (v : Tag) (U D : Phase N) (i : Draw N) :=
  directValue q v U i + (chartDrift 0-1/2)*vect q v U i 0 +
    D (coin N i)*vect q v.perp U i 0

variable {U : ℝ → Phase N} {D : Phase N}

theorem hotRateValue_cont (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (hU : ∀ τ, ContinuousAt (fun u => U u τ) s)
    (v : Tag) (D : Phase N) (i : Draw N) :
    ContinuousAt (fun u => hotRateValue (root u) v (U u) D i) s := by
  have ht := hU (coin N i)
  exact ((direct_cont hs hn ht v.p v.r (plane N i)).add
    (continuousAt_const.mul (vect_cont hs hn ht v.p v.r (plane N i) 0))).add
    (continuousAt_const.mul (vect_cont hs hn ht v.perp.p v.perp.r (plane N i) 0))

theorem hotRateValue_deriv (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (hU : ∀ τ, HasDerivAt (fun u => U u τ) (D τ) s)
    (v : Tag) (i : Draw N) :
    HasDerivAt (fun u => vect (root u) v (U u) i 0)
      (hotRateValue (root s) v (U s) D i) s :=
  hot_test_deriv hs hn (hU (coin N i)) v.p v.r (plane N i)

theorem origin_deriv (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (hU : ∀ τ, HasDerivAt (fun u => U u τ) (D τ) s)
    (v : Tag) (i : Draw N) (j : Fin 3) :
    HasDerivAt (fun u => origin (root u) v (U u) i j)
      (boostVec chartDrift (origin (root s) v (U s) i) (fast (root s) v (U s) D i) j) s :=
  moving_deriv hs hn (hU (coin N i)) v.a v.p v.r (plane N i) j

end Rotation

#print axioms Rotation.hotRateValue_cont
#print axioms Rotation.origin_deriv

end
end Landau.Sharp.TriMoment
