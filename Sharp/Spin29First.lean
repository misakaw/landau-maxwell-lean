module
public import Sharp.SplitHeat29Flight
public import Sharp.TagThreshold
public import Sharp.SplitHeat29LineWeights
public import Sharp.Coupon28Mass
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Velocity.Walk Landau.Angular

namespace Turn

/-- Enlarge a scalar score budget pointwise. -/
theorem score_bound_mono {d : ℕ} {μ : Measure (Space d)} {i : Fin d}
    {I J : ℝ} (h : SplitHeat.ScoreBound μ i I) (hIJ : I ≤ J) :
    SplitHeat.ScoreBound μ i J := by
  intro n f hf a w hw
  have hbase := h hf a w hw
  have hcoef : 0 ≤ w*a^2 := mul_nonneg hw.le (sq_nonneg a)
  have hterm := mul_le_mul_of_nonneg_left hIJ hcoef
  linarith

/-- The uniform cold-time score budget for every finite Gaussian tag. -/
theorem gaussian_tag_score_bound (d : ℕ) [NeZero d] {ι : Type*} [Fintype ι]
    {B : Cloud ι d} (hd : 2 ≤ d) (hs : Standard B.start) (hr : Rich B.start)
    {s : ℝ} (hspos : 0 < s) (label : ι) (i : Fin d) :
    SplitHeat.ScoreBound (tagFlow B label s) i ((bandClock d 0 s)⁻¹) := by
  have hmin : MinDiffusion B.start 0 := ⟨le_rfl, zero_le_one, hs.diffusivity_nonneg hd⟩
  have hu := tag_logs_of_deriv hd hs hmin
    (fun l => tag_branch_derivative hd hs hmin (B.z l)) hspos label
  have hh := CommonLinear.prescribed_law hd hs (dirac_second (B.z label)) zero_lt_one
  have hprob : IsProbabilityMeasure (tagFlow B label s) := hh.prob _ hspos.le
  have htagprob : IsProbabilityMeasure (law (tagLogKernel B 0 s label)) := hu.2 ▸ hprob
  have htail : Tails (law (tagLogKernel B 0 s label)) :=
    hu.2 ▸ hr.tail (B.z label) s hspos
  have hcap := (tag_prepared hd hs hmin hspos label).2 i
  intro n f hf a w hw
  have hbase := SplitHeat.score_of_tag hu.1 htail i hf a w hw
  have hcoef : 0 ≤ w*a^2 := mul_nonneg hw.le (sq_nonneg a)
  have hterm := mul_le_mul_of_nonneg_left hcap hcoef
  rw [hu.2]
  linarith

/-- Scalar rate budget on the shifted half-interval.  The `s⁻²` score
singularity is canceled by the quadratic time factors in the rotation term. -/
theorem cold_rate_budget_of_bounds {a s T K₁ I mi mj H Δ₀ C₀ Cᵢ CΔ : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (ha : a = T/2)
    (hs : a ≤ s) (hsT : s ≤ T)
    (hK₁ : K₁ ≤ C₀*(H+Δ₀^2)) (hC₀ : 0 ≤ C₀)
    (hI : I ≤ Cᵢ/s^2) (hCᵢ : 0 ≤ Cᵢ)
    (hM : 1/2 ≤ mj)
    (hgap : (mi-mj)^2 ≤ CΔ^2*s^2*Δ₀^2)
    (hH : 0 ≤ H) :
    K₁+4*(s-a)^2*(mi-mj)^2*I/mj ≤
      (C₀+8*Cᵢ*CΔ^2)*(H+Δ₀^2) := by
  have hspos : 0 < s := by rw [ha] at hs; linarith
  have hsa : 0 ≤ s-a := by rw [ha] at hs; linarith
  have hsa_le : s-a ≤ s := by linarith
  have hmpos : 0 < mj := by linarith
  have hinv : 1/mj ≤ 2 := by
    apply (div_le_iff₀ hmpos).2
    nlinarith
  have hrotcoef : 0 ≤ 4*(s-a)^2*(mi-mj)^2/mj := by positivity
  have hrot0 : 4*(s-a)^2*(mi-mj)^2*I/mj ≤
      4*(s-a)^2*(mi-mj)^2*(Cᵢ/s^2)/mj := by
    calc
      _ = (4*(s-a)^2*(mi-mj)^2/mj)*I := by ring
      _ ≤ (4*(s-a)^2*(mi-mj)^2/mj)*(Cᵢ/s^2) :=
        mul_le_mul_of_nonneg_left hI hrotcoef
      _ = _ := by ring
  have hs2 : s^2 ≤ 1 := by nlinarith [hsT, hT1]
  have hrot : 4*(s-a)^2*(mi-mj)^2*(Cᵢ/s^2)/mj ≤
      8*Cᵢ*CΔ^2*Δ₀^2 := by
    have hq : (s-a)^2 ≤ s^2 := by nlinarith
    have hprod : (s-a)^2*(mi-mj)^2 ≤ CΔ^2*s^4*Δ₀^2 := by
      calc
        _ ≤ s^2*(mi-mj)^2 := mul_le_mul_of_nonneg_right hq (sq_nonneg _)
        _ ≤ s^2*(CΔ^2*s^2*Δ₀^2) := mul_le_mul_of_nonneg_left hgap (sq_nonneg s)
        _ = CΔ^2*s^4*Δ₀^2 := by ring
    have hfac : s^2/mj ≤ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hinv (sq_nonneg s)
      have hmul' : s^2*(1/mj) ≤ 2 := by nlinarith [hmul, hs2]
      simpa [div_eq_mul_inv] using hmul'
    have hscale : 0 ≤ 4*Cᵢ*CΔ^2*Δ₀^2 := by positivity
    have hbound := mul_le_mul_of_nonneg_left hfac hscale
    have hmul := mul_le_mul_of_nonneg_left hprod
      (by positivity : 0 ≤ 4*Cᵢ/(s^2*mj))
    have hmul' : 4*Cᵢ*(s-a)^2*(mi-mj)^2/(s^2*mj) ≤
        4*Cᵢ*CΔ^2*Δ₀^2*s^2/mj := by
      field_simp [hspos.ne', hmpos.ne'] at hmul ⊢
      nlinarith [hmul]
    calc
      _ = 4*Cᵢ*(s-a)^2*(mi-mj)^2/(s^2*mj) := by field_simp [hspos.ne',hmpos.ne']
      _ ≤ 4*Cᵢ*CΔ^2*Δ₀^2*s^2/mj := hmul'
      _ = 4*Cᵢ*CΔ^2*Δ₀^2*(s^2/mj) := by ring
      _ ≤ 4*Cᵢ*CΔ^2*Δ₀^2*2 := hbound
      _ = 8*Cᵢ*CΔ^2*Δ₀^2 := by ring
  calc
    _ ≤ C₀*(H+Δ₀^2)+8*Cᵢ*CΔ^2*Δ₀^2 := by linarith [hK₁,hrot0,hrot]
    _ ≤ (C₀+8*Cᵢ*CΔ^2)*(H+Δ₀^2) := by
      have hcros : 0 ≤ (8*Cᵢ*CΔ^2)*H := by positivity
      have hbase : 0 ≤ C₀*H := mul_nonneg hC₀ hH
      nlinarith [hcros, hbase, hH, hCᵢ]

/-- The provision account is controlled by initial cold coordinate energy
 and a scalar bound on the supplement term. -/
theorem provision_cold_account_bound {d : ℕ} {μ : Measure (Space d)}
    {p z : Space d} {i j : Fin d} {T s Cw Cs H Δ₀ : ℝ}
    (hCw : 0 ≤ Cw) (hCs : 0 ≤ Cs)
    (hwi : evolve p T 0 i ≤ Cw) (hwj : evolve p T 0 j ≤ Cw)
    (hside : (z i)^2+(z j)^2 ≤ H)
    (hsupp : s*supplement μ p i j ≤ Cs*Δ₀^2) :
    provision μ p T (vSq z) i j s ≤ (Cw+Cs)*(H+Δ₀^2) := by
  unfold provision
  have hside' : (z j)^2+(z i)^2 ≤ H := by linarith
  have hinitial : evolve p T 0 i*(z j)^2+evolve p T 0 j*(z i)^2 ≤ Cw*H := by
    calc
      _ ≤ Cw*((z j)^2+(z i)^2) := by
        calc
          _ ≤ Cw*(z j)^2+Cw*(z i)^2 := by
            exact add_le_add
              (mul_le_mul_of_nonneg_right hwi (sq_nonneg (z j)))
              (mul_le_mul_of_nonneg_right hwj (sq_nonneg (z i)))
          _ = _ := by ring
      _ ≤ Cw*H := mul_le_mul_of_nonneg_left hside' hCw
  calc
    _ = (evolve p T 0 i*(z j)^2+evolve p T 0 j*(z i)^2)+
        s*supplement μ p i j := by simp [vSq]
    _ ≤ Cw*H+Cs*Δ₀^2 := add_le_add hinitial hsupp
    _ ≤ (Cw+Cs)*(H+Δ₀^2) := by nlinarith [sq_nonneg Δ₀, hCw, hCs]

/-- The backward-evolved cold coefficient of the beam design stays bounded
uniformly as the hot terminal coefficient grows like `T⁻¹`. -/
theorem line_cold_backweight_bound {d : ℕ} [NeZero d] {k i : Fin d}
    {T : ℝ} (hd : 2 ≤ d) (hT : 0 < T) (hT1 : T ≤ 1) (hik : i ≠ k) :
    evolve (axis k (4/T) 4) T 0 i ≤ 4+4*(fast d-2) := by
  have hq : 0 < order d := order_pos hd
  have hf : 2 ≤ fast d := by
    have hh : 0 < 2/(order d:ℝ) := div_pos (by norm_num) hq
    unfold fast
    nlinarith [hh]
  have hgap : Real.exp (-2*T)-Real.exp (-fast d*T) ≤ (fast d-2)*T := by
    have hlinear := Real.add_one_le_exp (-(fast d-2)*T)
    have hmul := mul_le_mul_of_nonneg_left hlinear (Real.exp_pos (-2*T)).le
    rw [← Real.exp_add, show -2*T + -(fast d-2)*T = -fast d*T by ring] at hmul
    have hdecay : Real.exp (-2*T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [hmul, mul_le_mul_of_nonneg_right hdecay
      (mul_nonneg (sub_nonneg.mpr hf) hT.le)]
  have hα : avg (axis k (4/T) 4) = (4/T+order d*4)/(d:ℝ) := by
    simp [avg, axis_sum]
  have hαT : (4/T+order d*4)/(d:ℝ)*T ≤ 4 := by
    have hdpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    rw [div_mul_eq_mul_div, div_le_iff₀ hdpos]
    have hdeq : (d:ℝ)=order d+1 := by simp [order]
    rw [hdeq]
    field_simp [hT.ne']
    nlinarith [hT1]
  rw [evolve, hα]
  have hcoeff : 0 ≤ (4/T+order d*4)/(d:ℝ) := by positivity
  have hcoeffT : 0 ≤ (fast d-2)*T :=
    mul_nonneg (sub_nonneg.mpr hf) hT.le
  have hbase : (4/T+order d*4)/(d:ℝ)*
      (Real.exp (-2*T)-Real.exp (-fast d*T)) ≤ 4*(fast d-2) := by
    have hmul := mul_le_mul_of_nonneg_left hgap hcoeff
    have htmp : (4/T+order d*4)/(d:ℝ)*(fast d-2)*T ≤ 4*(fast d-2) := by
      calc
        _ = ((4/T+order d*4)/(d:ℝ)*T)*(fast d-2) := by ring_nf
        _ ≤ 4*(fast d-2) := mul_le_mul_of_nonneg_right hαT (sub_nonneg.mpr hf)
    calc
      _ ≤ (4/T+order d*4)/(d:ℝ)*(fast d-2)*T := by nlinarith [hmul]
      _ ≤ 4*(fast d-2) := htmp
  have he : Real.exp (-fast d*T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hf,hT])
  have hidentity : (4/T+order d*4)/(d:ℝ)*Real.exp (-2*T)+
      (4-(4/T+order d*4)/(d:ℝ))*Real.exp (-fast d*T) =
      4*Real.exp (-fast d*T)+
        (4/T+order d*4)/(d:ℝ)*(Real.exp (-2*T)-Real.exp (-fast d*T)) := by ring
  calc
    _ = (4/T+order d*4)/(d:ℝ)*Real.exp (-2*T)+
        (4-(4/T+order d*4)/(d:ℝ))*Real.exp (-fast d*T) := by
      have hi : axis k (4/T) 4 i = 4 := by simp [axis, hik]
      rw [hi, show 2*(0-T) = -2*T by ring,
        show fast d*(0-T) = -fast d*T by ring]
    _ = 4*Real.exp (-fast d*T)+
        (4/T+order d*4)/(d:ℝ)*(Real.exp (-2*T)-Real.exp (-fast d*T)) := hidentity
    _ ≤ 4+4*(fast d-2) := by nlinarith [hbase, he]

/-- For a cold pair, the large hot terminal weight costs only a bounded
multiple of the squared cold diffusivity gap after integration to time `s`. -/
theorem line_cold_supplement_bound {d : ℕ} [NeZero d] {μ : Measure (Space d)}
    {k i j : Fin d} {T s : ℝ} (hd : 2 ≤ d) (hT : 0 < T) (hT1 : T ≤ 1)
    (hs : 0 ≤ s) (hsT : s ≤ T) (hjk : j ≠ k)
    (hdi : 1/2 ≤ diffusivity μ i) :
    s*supplement μ (axis k (4/T) 4) i j ≤
      48*(diffusivity μ i-diffusivity μ j)^2 := by
  have havg : avg (axis k (4/T) 4) ≤ 4/T+4 := by
    have hqpos : 0 < order d := order_pos hd
    rw [avg, axis_sum]
    have hdpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hdeq : (d:ℝ)=order d+1 := by simp [order]
    rw [hdeq]
    have hden : 0 < order d+1 := by nlinarith [hdpos,hdeq]
    rw [div_le_iff₀ hden]
    have hprod : 0 ≤ order d*T := mul_nonneg hqpos.le hT.le
    field_simp [hT.ne']
    nlinarith [hprod]
  have hnum : 2*(4+avg (axis k (4/T) 4)) ≤ 24/T := by
    have hTinv : 1 ≤ 1/T := (one_le_div hT).2 hT1
    have hsum : 4+avg (axis k (4/T) 4) ≤ 12*(1/T) := by
      have hmul := add_le_add_left hTinv (4:ℝ)
      have h8 : 8 ≤ 8/T := by
        apply (le_div_iff₀ hT).2
        nlinarith [hT1]
      have h8' : 8 ≤ 8*(1/T) := by simpa [div_eq_mul_inv] using h8
      calc
        _ ≤ 4/T+8 := by linarith [havg]
        _ = 4*(1/T)+8 := by ring
        _ ≤ 4*(1/T)+8*(1/T) := by nlinarith [h8']
        _ = 12*(1/T) := by ring
    calc
      _ ≤ 2*(12*(1/T)) := by nlinarith [hsum]
      _ = 24/T := by ring
  have hdi_pos : 0 < diffusivity μ i := lt_of_lt_of_le (by norm_num) hdi
  have hcoef : 2*(4+avg (axis k (4/T) 4))/diffusivity μ i ≤ 48/T := by
    apply (div_le_iff₀ hdi_pos).2
    have hden : 24/T ≤ (48/T)*diffusivity μ i := by
      calc
        _ = (48/T)*(1/2) := by ring
        _ ≤ (48/T)*diffusivity μ i :=
          mul_le_mul_of_nonneg_left hdi (by positivity)
    exact hnum.trans hden
  have hrate : s*(2*(4+avg (axis k (4/T) 4))/diffusivity μ i) ≤ 48 := by
    have hmul := mul_le_mul_of_nonneg_left hcoef hs
    have hst : s*(48/T) ≤ 48 := by
      have heq : s*(48/T)=48*s/T := by ring
      rw [heq]
      apply (div_le_iff₀ hT).2
      nlinarith [hsT]
    linarith
  unfold supplement
  have hpj : (axis k (4/T) 4) j = 4 := by simp [axis, hjk]
  rw [hpj]
  calc
    _ = (s*(2*(4+avg (axis k (4/T) 4))/diffusivity μ i))*
        (diffusivity μ i-diffusivity μ j)^2 := by ring
    _ ≤ 48*(diffusivity μ i-diffusivity μ j)^2 :=
      mul_le_mul_of_nonneg_right hrate (sq_nonneg _)

/-- At a maximizing hot axis of a standard covariance, every cold
diffusivity is at least one half, and the cold gap has the trace bound. -/
theorem line_cold_geometry_bounds {d : ℕ} {μ : Measure (Space d)}
    {k i j : Fin d} (hd : 2 ≤ d) (hs : Standard μ)
    (hmax : ∀ l, diagonal μ l ≤ diagonal μ k)
    (hik : i ≠ k) (hjk : j ≠ k) :
    1/2 ≤ diffusivity μ i ∧
      order d*(diffusivity μ i-diffusivity μ j)^2 ≤
        diffusivity μ k*(diagonal μ i+diagonal μ j) := by
  have hlow := Turn.cold_lower hd hs hmax hik
  have hqpos : 0 < order d := order_pos hd
  have hdeq : (d:ℝ) = order d+1 := by simp [order]
  have hi : 1/2 ≤ diffusivity μ i := by nlinarith [hlow,hqpos]
  exact ⟨hi,Turn.cold_gap hd hs hik hjk⟩

/-- In the cold half bridge, prescribed cold coefficients remain above one
half because they interpolate between the initial cold coefficient and one. -/
theorem line_cold_prescribed_lower {d : ℕ} {μ : Measure (Space d)}
    {k i : Fin d} {s : ℝ} (hd : 2 ≤ d) (hs : Standard μ)
    (hmax : ∀ l, diagonal μ l ≤ diagonal μ k)
    (hik : i ≠ k) (hs0 : 0 ≤ s) :
    1/2 ≤ prescribed μ s i := by
  have hlow := Turn.cold_lower hd hs hmax hik
  have hqpos : 0 < order d := order_pos hd
  have hdeq : (d:ℝ) = order d+1 := by simp [order]
  have hdi : 1/2 ≤ diffusivity μ i := by nlinarith [hlow,hqpos]
  have hθ0 := (thermalFactor_pos d s).le
  have hθ1 := thermalFactor_le hd hs0
  have heq : prescribed μ s i =
      (1-thermalFactor d s)+thermalFactor d s*diffusivity μ i := by
    unfold prescribed
    ring
  rw [heq]
  nlinarith [hdi,hθ0,hθ1]

/-- The designed hot coefficient dominates time on the late half interval
when the initial hot diffusivity is below the clock scale. -/
theorem line_hot_prescribed_lower {d : ℕ} {μ : Measure (Space d)}
    {k : Fin d} {T s : ℝ} (hd : 2 ≤ d) (hsStd : Standard μ)
    (hT : 0 < T) (hT1 : T ≤ 1/2)
    (hs : T/2 ≤ s) :
    T ≤ prescribed μ s k := by
  have hδ0 : 0 ≤ diffusivity μ k :=
    hsStd.diffusivity_nonneg hd k
  have hrate : 4 ≤ relaxationRate d := relaxationRate_ge_four hd
  have hθ : thermalFactor d s ≤ Real.exp (-2*T) := by
    unfold thermalFactor
    apply Real.exp_le_exp.mpr
    have hs0 : 0 ≤ s := by linarith
    have hprod : 2*T ≤ relaxationRate d*s := by
      calc
        2*T ≤ 4*s := by nlinarith [hs]
        _ ≤ relaxationRate d*s := mul_le_mul_of_nonneg_right hrate hs0
    linarith
  have hscale : T ≤ scale T := by
    unfold scale
    rw [show -2*T = -(2*T) by ring,Real.exp_neg,le_sub_comm,
      inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*T))
      (by linarith : 0 ≤ 1-T)]
  have heq : prescribed μ s k =
      (1-thermalFactor d s)+thermalFactor d s*diffusivity μ k := by
    unfold prescribed
    ring
  rw [heq]
  have hthermal : scale T ≤ 1-thermalFactor d s := by
    unfold scale
    linarith [hθ]
  have hterm : 0 ≤ thermalFactor d s*diffusivity μ k :=
    mul_nonneg (thermalFactor_pos d s).le hδ0
  linarith [hthermal,hscale,hterm]

/-- In the late half of a small clock interval, the designed axis weights
have reciprocal below the corresponding prescribed diffusion coefficients.
The exponential lower bound is stated explicitly so this estimate can be
reused with any chosen small-time cutoff. -/
theorem line_axis_inverse_bound {d : ℕ} [NeZero d] {μ : Measure (Space d)}
    {k : Fin d} {T s : ℝ} (hd : 2 ≤ d) (hT : 0 < T) (hT1 : T ≤ 1)
    (hs : T/2 ≤ s) (hsT : s ≤ T)
    (hExp : 1/2 ≤ Real.exp (-fast d*T/2))
    (hMhot : T ≤ prescribed μ s k)
    (hMcold : ∀ i, i ≠ k → 1/2 ≤ prescribed μ s i) :
    ∀ i, 1/((SplitHeat.Orbit.clock.scheme μ k (axis k (4/T) 4) T).p s i) ≤
      (SplitHeat.Orbit.clock.scheme μ k (axis k (4/T) 4) T).M s i := by
  intro i
  let w : ℝ := 4/T
  let p : Space d := axis k w 4
  have hq : 0 < (order d:ℝ) := order_pos hd
  have hf : 2 ≤ fast d := by
    have hiq : 0 < 2/(order d:ℝ) := div_pos (by norm_num) hq
    unfold fast
    nlinarith [hiq]
  have hτ : s-T ≤ 0 := sub_nonpos.mpr hsT
  have hEfast : Real.exp (-fast d*T/2) ≤ Real.exp (fast d*(s-T)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (by positivity : 0 ≤ fast d)]
  have hE2 : Real.exp (-fast d*T/2) ≤ Real.exp (2*(s-T)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hs, hsT, hf, hT]
  have hw : 0 < w := by dsimp [w]; positivity
  have hwz : 4 ≤ w := by
    dsimp [w]
    rw [le_div_iff₀ hT]
    nlinarith [hT1]
  have hbar : 0 ≤ ((w+order d*4)/(d:ℝ)) := by positivity
  have hbarw : (w+order d*4)/(d:ℝ) ≤ w := by
    have hdpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hq4 : order d*4 ≤ order d*w := mul_le_mul_of_nonneg_left hwz hq.le
    have hdeq : (d:ℝ) = order d+1 := by simp [order]
    rw [div_le_iff₀ hdpos]
    rw [hdeq]
    nlinarith [hq4]
  have hbar4 : 4 ≤ (w+order d*4)/(d:ℝ) := by
    have hdpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hdeq : (d:ℝ) = order d+1 := by simp [order]
    rw [le_div_iff₀ hdpos]
    rw [hdeq]
    nlinarith [hwz]
  have havg : avg p = (w+order d*4)/(d:ℝ) := by
    simp [avg, p, axis_sum]
  have hR : 2/T ≤ SplitHeat.BeamModel.R d w 4 T s := by
    rw [SplitHeat.BeamModel.R, SplitHeat.BeamModel.weight]
    have h₁ : (w+order d*4)/(d:ℝ)*Real.exp (2*(s-T)) ≥
        (w+order d*4)/(d:ℝ)*Real.exp (-fast d*T/2) :=
      mul_le_mul_of_nonneg_left hE2 hbar
    have h₂ : (w-(w+order d*4)/(d:ℝ))*Real.exp (fast d*(s-T)) ≥
        (w-(w+order d*4)/(d:ℝ))*Real.exp (-fast d*T/2) :=
      mul_le_mul_of_nonneg_left hEfast (sub_nonneg.mpr hbarw)
    have hbase : w*Real.exp (-fast d*T/2) =
        (w+order d*4)/(d:ℝ)*Real.exp (-fast d*T/2)+
          (w-(w+order d*4)/(d:ℝ))*Real.exp (-fast d*T/2) := by ring
    have hlow : 2/T ≤ w*Real.exp (-fast d*T/2) := by
      calc
        _ = (4/T)*(1/2) := by ring
        _ ≤ (4/T)*Real.exp (-fast d*T/2) :=
          mul_le_mul_of_nonneg_left hExp (by positivity)
    nlinarith [h₁,h₂,hbase,hlow]
  have hL : 2 ≤ SplitHeat.BeamModel.L d w 4 T s := by

    have h₁ : (w+order d*4)/(d:ℝ)*Real.exp (2*(s-T)) ≥
        (w+order d*4)/(d:ℝ)*Real.exp (-fast d*T/2) :=
      mul_le_mul_of_nonneg_left hE2 hbar
    have h₂ : Real.exp (fast d*(s-T)) ≤ Real.exp (2*(s-T)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hτ, hf]
    have h₃ : (w+order d*4)/(d:ℝ) ≥ 4 := hbar4
    have hlow : 2 ≤ 4*Real.exp (-fast d*T/2) := by nlinarith [hExp]
    have hdiff : 0 ≤ Real.exp (2*(s-T))-Real.exp (fast d*(s-T)) := sub_nonneg.mpr h₂
    have hLid : SplitHeat.BeamModel.L d w 4 T s =
        4*Real.exp (fast d*(s-T)) +
          (w+order d*4)/(d:ℝ)*(Real.exp (2*(s-T))-Real.exp (fast d*(s-T))) := by
      unfold SplitHeat.BeamModel.L SplitHeat.BeamModel.weight
      ring
    have hbase : 2 ≤ 4*Real.exp (fast d*(s-T)) :=
      hlow.trans (mul_le_mul_of_nonneg_left hEfast (by norm_num : (0:ℝ) ≤ 4))
    rw [hLid]
    nlinarith [hbase, mul_nonneg hbar hdiff]
  have hA : (SplitHeat.Orbit.clock.scheme μ k (axis k (4/T) 4) T).p s i =
      evolve (axis k (4/T) 4) T s i := rfl
  have hM : (SplitHeat.Orbit.clock.scheme μ k (axis k (4/T) 4) T).M s i = prescribed μ s i := rfl
  by_cases hik : i = k
  · subst i
    rw [hA,hM]
    have hR' : 2/T ≤ SplitHeat.BeamModel.R d (4/T) 4 T s := by simpa [w] using hR
    have hRe : evolve (axis k (4/T) 4) T s k = SplitHeat.BeamModel.R d (4/T) 4 T s := by
      rw [SplitHeat.BeamModel.weights]
      simp [axis]
    have hpos : 0 < evolve (axis k (4/T) 4) T s k := by
      rw [hRe]
      exact lt_of_lt_of_le (by positivity) hR'
    have hinv : 1/(evolve (axis k (4/T) 4) T s k) ≤ T/2 := by
      apply (div_le_iff₀ hpos).2
      rw [hRe]
      have hh := hR'
      have hT2 : 0 ≤ T/2 := by positivity
      calc
        1 = (T/2)*(2/T) := by field_simp [hT.ne']
        _ ≤ (T/2)*SplitHeat.BeamModel.R d (4/T) 4 T s :=
          mul_le_mul_of_nonneg_left hh hT2
    have hT2 : T/2 ≤ T := by linarith
    exact hinv.trans (hT2.trans hMhot)
  · rw [hA,hM]
    have hLe : evolve (axis k (4/T) 4) T s i = SplitHeat.BeamModel.L d (4/T) 4 T s := by
      rw [SplitHeat.BeamModel.weights]
      simp [axis,hik]
    have hpos : 0 < evolve (axis k (4/T) 4) T s i := by
      rw [hLe]
      linarith [hL]
    have hinv : 1/(evolve (axis k (4/T) 4) T s i) ≤ 1/2 := by
      apply (div_le_iff₀ hpos).2
      rw [hLe]
      linarith [hL]
    exact hinv.trans (hMcold i hik)

end Turn
end Dual
end
end Landau.Sharp
