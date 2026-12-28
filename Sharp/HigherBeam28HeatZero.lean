module
public import Sharp.Drift28Axes
@[expose] public section
namespace Landau.Sharp
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Dual.Delta.Axes

/-- The optimal Cramér–Rao weight, with its heat floor. -/
def heatWeight (P U h : ℝ) := max (2*h) (Real.sqrt (P/U))

/-- One coordinate of the projected terminal cost. -/
def heatCost (P U h : ℝ) :=
  (P / heatWeight P U h + (heatWeight P U h - 2*h)*U) / 2

def heatMargin (q : ℝ) (L P Q U V h : ℝ → ℝ) (t : ℝ) :=
  L t - heatCost (P t) (U t) (h t) - q*heatCost (Q t) (V t) (h t)

theorem heatCost_restricted {P U h : ℝ}
    (hh : Real.sqrt (P/U) ≤ 2*h) (hpos : 0 < h) :
    heatCost P U h = P/(4*h) := by
  unfold heatCost heatWeight
  rw [max_eq_left hh]
  field_simp [ne_of_gt hpos]
  ring

theorem heatCost_free {P U h : ℝ} (hp : 0 < P) (hu : 0 < U)
    (hh : 2*h ≤ Real.sqrt (P/U)) :
    heatCost P U h = Real.sqrt (P*U)-h*U := by
  unfold heatCost heatWeight
  rw [max_eq_right hh]
  have hsu : Real.sqrt U ≠ 0 := (Real.sqrt_ne_zero').2 hu
  have hsp : Real.sqrt P ≠ 0 := (Real.sqrt_ne_zero').2 hp
  have hdiv : P / Real.sqrt (P/U) = Real.sqrt (P*U) := by
    calc
      P / Real.sqrt (P/U) = P / (Real.sqrt P / Real.sqrt U) := by
        rw [Real.sqrt_div hp.le]
      _ = Real.sqrt P * Real.sqrt U := by
        field_simp [hsp,hsu]
        nlinarith [Real.sq_sqrt hp.le]
      _ = Real.sqrt (P*U) := (Real.sqrt_mul hp.le U).symm
  have hmul : Real.sqrt (P/U)*U = Real.sqrt (P*U) := by
    calc
      Real.sqrt (P/U)*U = (Real.sqrt P/Real.sqrt U)*U := by
        rw [Real.sqrt_div hp.le]
      _ = Real.sqrt P * Real.sqrt U := by
        field_simp [hsu]
        nlinarith [Real.sq_sqrt hu.le]
      _ = Real.sqrt (P*U) := (Real.sqrt_mul hp.le U).symm
  rw [hdiv]
  have hmul' : (Real.sqrt (P/U) - 2*h)*U = Real.sqrt (P*U) - 2*h*U := by
    calc
      (Real.sqrt (P/U) - 2*h)*U = Real.sqrt (P/U)*U - 2*h*U := by ring
      _ = Real.sqrt (P*U) - 2*h*U := by rw [hmul]
  rw [hmul']
  ring

/-- Near zero, the constrained hot coordinate is on the heat-floor branch
and the cold coordinate is on the unconstrained branch. These are exactly
the two scalar limits needed for a positive local certificate. -/
theorem heatMargin_tendsto_zero
    {L P Q U V h : ℝ → ℝ}
    (hL : Tendsto (fun t => L t/t) (𝓝[>] (0:ℝ)) (𝓝 (55/18)))
    (hP : Tendsto (fun t => P t/(4*h t*t)) (𝓝[>] (0:ℝ))
      (𝓝 ((1729277:ℝ)/7464960)))
    (hQV : Tendsto (fun t => Real.sqrt (Q t*V t)/t) (𝓝[>] (0:ℝ))
      (𝓝 (Real.sqrt 1033/36)))
    (hHV : Tendsto (fun t => h t*V t/t) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hhot : ∀ᶠ t in 𝓝[>] (0:ℝ), Real.sqrt (P t/U t) ≤ 2*h t)
    (hcold : ∀ᶠ t in 𝓝[>] (0:ℝ), 2*h t ≤ Real.sqrt (Q t/V t))
    (hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < h t)
    (hPpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < P t)
    (hUpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < U t)
    (hQpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < Q t)
    (hVpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < V t) :
    Tendsto (fun t => heatMargin 3 L P Q U V h t / t) (𝓝[>] (0:ℝ))
      (𝓝 (55/18 - (1729277:ℝ)/7464960 - 3*(Real.sqrt 1033/36))) := by
  have hfree : Tendsto (fun t => Real.sqrt (Q t*V t)/t - h t*V t/t)
      (𝓝[>] (0:ℝ)) (𝓝 (Real.sqrt 1033/36)) := by
    simpa using hQV.sub hHV
  have hsum : Tendsto
      (fun t => L t/t - P t/(4*h t*t) - 3*(Real.sqrt (Q t*V t)/t-h t*V t/t))
      (𝓝[>] (0:ℝ))
      (𝓝 (55/18 - (1729277:ℝ)/7464960 - 3*(Real.sqrt 1033/36))) := by
    convert (hL.sub hP).sub (hfree.const_mul 3) using 1
  refine hsum.congr' ?_
  filter_upwards [hhot,hcold,hpos,hPpos,hUpos,hQpos,hVpos]
    with t hhot' hcold' hpos' hPpos' hUpos' hQpos' hVpos'
  have ha := heatCost_restricted hhot' hpos'
  have hb := heatCost_free hQpos' hVpos' hcold'
  simp only [heatMargin,ha,hb]
  ring

theorem heatMargin_limit_pos :
    0 < 55/18 - (1729277:ℝ)/7464960 - 3*(Real.sqrt 1033/36) := by
  have hs : Real.sqrt 1033 < (643:ℝ)/20 := by
    have hsq : (Real.sqrt 1033)^2 = 1033 := Real.sq_sqrt (by norm_num)
    have hnum : (1033:ℝ) < (643/20)^2 := by norm_num
    nlinarith [Real.sqrt_nonneg (1033:ℝ),hsq,hnum]
  nlinarith

theorem heatMargin_pos_eventually
    {L P Q U V h : ℝ → ℝ}
    (hL : Tendsto (fun t => L t/t) (𝓝[>] (0:ℝ)) (𝓝 (55/18)))
    (hP : Tendsto (fun t => P t/(4*h t*t)) (𝓝[>] (0:ℝ))
      (𝓝 ((1729277:ℝ)/7464960)))
    (hQV : Tendsto (fun t => Real.sqrt (Q t*V t)/t) (𝓝[>] (0:ℝ))
      (𝓝 (Real.sqrt 1033/36)))
    (hHV : Tendsto (fun t => h t*V t/t) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hhot : ∀ᶠ t in 𝓝[>] (0:ℝ), Real.sqrt (P t/U t) ≤ 2*h t)
    (hcold : ∀ᶠ t in 𝓝[>] (0:ℝ), 2*h t ≤ Real.sqrt (Q t/V t))
    (hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < h t)
    (hPpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < P t)
    (hUpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < U t)
    (hQpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < Q t)
    (hVpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < V t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < heatMargin 3 L P Q U V h t := by
  have hm := heatMargin_tendsto_zero hL hP hQV hHV hhot hcold hpos hPpos hUpos hQpos hVpos
  have hmpos := heatMargin_limit_pos
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ),
      0 < heatMargin 3 L P Q U V h t / t := by
    have hnb : Set.Ioi (0:ℝ) ∈ 𝓝
        (55/18 - (1729277:ℝ)/7464960 - 3*(Real.sqrt 1033/36)) :=
      isOpen_Ioi.mem_nhds hmpos
    exact hm.eventually hnb
  filter_upwards [hev,self_mem_nhdsWithin] with t hm' ht
  have ht' : 0 < t := by simpa using ht
  exact (div_pos_iff_of_pos_right ht').mp hm'

#print axioms heatCost_restricted
#print axioms heatCost_free
#print axioms heatMargin_tendsto_zero
#print axioms heatMargin_pos_eventually

end Dual.Delta.Axes
end
end Landau.Sharp
