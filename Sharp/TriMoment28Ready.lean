module
public import Sharp.TriMoment28End
public import Sharp.TriMoment28Prices
public import Sharp.TriMoment28Root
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

open scoped Matrix
open TriGauss (squareTrace)
variable {N : ℕ}

def rate0 (q : ℝ) (N : ℕ) (σ : Pattern N) :=
  hotRate q (col q N σ 0) (dcol q N σ 0)
def rate1 (q : ℝ) (N : ℕ) (σ : Pattern N) :=
  sideRate q (col q N σ 1) (dcol q N σ 1)
def turn1 (q : ℝ) (N : ℕ) (σ : Pattern N) :=
  sideMean (Estimates.width q) (col q N σ 1)
def direct1 (q : ℝ) (N : ℕ) (σ : Pattern N) :=
  directRate q (col q N σ 1) (dcol q N σ 1)

/-- All expectations here are over the *same* finite plane/sign tree. -/
structure Ready (q : ℝ) (N : ℕ) : Prop where
  clock : q ∈ Ico (1/2:ℝ) 1
  mesh : 5 ≤ N
  hot : uniform (fun σ => 3*bill (metric q N σ) (rate0 q N σ)) ≤ 2/5
  cold : uniform (fun σ => 2*bill (metric q N σ) (rate1 q N σ)) ≤ 59/100
  angle : uniform (fun σ => 2*bill (metric q N σ) (turn1 q N σ)) ≤ 5/3
  direct : uniform (fun σ => 2*(direct1 q N σ)^2) ≤ 89/1000
  fourth : uniform (fun σ => 4*(turn1 q N σ 0)^4) ≤ 3
  gammaSq : uniform (fun σ => squareTrace (gamma q N σ) (metric q N σ)/2) ≤ 69/100
  cross : uniform (fun σ => Matrix.trace
    (gamma q N σ * metric q N σ * gap q N σ * metric q N σ)) ≤ 31/100
  diffSq : uniform (fun σ => squareTrace (gap q N σ) (metric q N σ)/2) ≤ 63/100
  trace2 : uniform (fun σ => sideTr (metric q N σ)) ≤ 7/4
  trace4 : uniform (fun σ => sideTr (metric q N σ)^2) ≤ 9/2

theorem Ready.pos (h : Ready q N) : 0 < N := by have := h.mesh;omega

theorem ready_of_prices (hq : q ∈ Ico (1/2:ℝ) 1) (hn : 5 ≤ N)
    (H : Estimates.Prices q N) : Ready q N := by
  have hN : 0 < N := by omega
  have ha : terminal rule Ax.model q N = fun σ => column q N σ 0 := rfl
  have hs : terminal rule Side.model q N = fun σ => column q N σ 1 := rfl
  have hp := pen_column hq hN 0 (by decide)
  have hr := pen_column hq hN 1 (by decide)
  have he := sigma_cov hq hN
  refine ⟨hq, hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [cost_end,ha,hot_price hq,hp,column_eval,rate0,dcol] using H.hot
  · simpa only [cost_end,hs,cold_price hq,hr,column_eval,rate1,dcol] using H.cold
  · simpa only [cost_end,hs,turn_price hq,hr,column_eval,turn1] using H.angle
  · simpa only [cost_end,hs,direct_price hq,column_eval,direct1,dcol] using H.direct
  · simpa only [cost_end,hs,fourth_price hq,column_eval,turn1,div_one] using H.fourth
  · simpa only [cost_end,gamma_price hq,movement,pen,he,gamma,covFlow,metric] using H.gammaSq
  · simpa only [cost_end,cross_price hq,movement,pen,offset,he,gamma,covFlow,metric,gap]
      using H.cross
  · simpa only [cost_end,difference_price hq,pen,offset,he,metric,gap] using H.diffSq
  · simpa only [cost_end,trace_price hq,pen,he,metric] using H.trace2
  · simpa only [cost_end,trace_square_price hq,pen,he,metric] using H.trace4

theorem ready_compact {K : Set ℝ} (hK : IsCompact K) (hb : K ⊆ Ico (76/77:ℝ) 1) :
    ∀ᶠ N : ℕ in atTop, ∀ q ∈ K, Ready q N := by
  filter_upwards [Estimates.on_compact hK hb,eventually_ge_atTop 5] with M hM hn
  intro u hu
  exact ready_of_prices ⟨by linarith only [(hb hu).1],(hb hu).2⟩ hn (hM u hu)

/-- No single mesh is asserted to work all the way down to zero width. -/
theorem ready_interval {a b : ℝ} (ha : 0 < a) (hb : b ≤ 77/1521) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc a b, Ready (root s) N := by
  have hk : root '' Icc a b ⊆ Ico (76/77:ℝ) 1 := by
    rintro _ ⟨s,hs,rfl⟩
    exact root_band ⟨ha.trans_le hs.1,hs.2.trans hb⟩
  filter_upwards [ready_compact (isCompact_Icc.image root_continuous) hk] with M hM
  exact fun s hs => hM _ ⟨s,hs,rfl⟩

end Rotation

#print axioms Rotation.ready_interval

end
end Landau.Sharp.TriMoment
