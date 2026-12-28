module
public import Sharp.FastLate28D3
public import Sharp.SliceContinue

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval BigOperators
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace FastLateD3

private theorem d3a_exp_power (t : ℝ) (n : ℕ) :
    Real.exp (-t)^n = Real.exp (-(n:ℝ)*t) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, ← Real.exp_add]
      congr 1
      push_cast
      ring

/-- Actual time-dependent three-dimensional chord cap for the regularized
flow. -/
private theorem actual_chord_bound {μ : Measure (Space 3)} {i : Fin 3}
    {t v u s R B M L T : ℝ} (ht : 0 < t) (hv : v = Real.exp (-t))
    (hU : u = Real.exp (-2*t)) (hS : s = 1-u)
    (hR : R = thermalFactor 3 t) (hB : B = (u-R)/2)
    (hM : M = 2*v^5*(1-v))
    (hL : L = (s-B/2+M)/((s-B)*(s+B/2)))
    (hT : diagonal μ i = T) (hTle : T ≤ 3) :
    chordInfo μ 0 ((3:ℝ)/order 3) t i ≤ L := by
  have huv : u = v^2 := by
    calc
      u = Real.exp (-2*t) := hU
      _ = Real.exp (-t)^2 := (d3a_exp_power t 2).symm
      _ = v^2 := by rw [← hv]
  have hRv : R = v^6 := by
    have hrate : relaxationRate 3 = 6 := by norm_num [relaxationRate,order]
    calc
      R = thermalFactor 3 t := hR
      _ = Real.exp (-(6:ℝ)*t) := by rw [thermalFactor,hrate]
      _ = Real.exp (-t)^6 := (d3a_exp_power t 6).symm
      _ = v^6 := by rw [← hv]
  have hqβ : (order 3)*(1/order 3) = 1 := by norm_num [order]
  have hfc : fisherClock 3 t = s-B := by
    rw [fisherClock,←hU,←hR,←hS]
    norm_num [order]
    rw [←hB]
  have hband0 : bandClock 3 0 t = s-B := by simpa [bandClock] using hfc
  have hdrift : Chord.driftWidth 3 t = B := by
    rw [Chord.driftWidth_eq,←hU,←hR]
    norm_num [order]
    rw [←hB]
  have htop : (3:ℝ)/order 3 = 1+1/2 := by norm_num [order]
  have hbandTop : bandClock 3 ((3:ℝ)/order 3) t = s+B/2 := by
    rw [Chord.band_expansion,hfc,htop,hdrift]
    ring
  have hscl : scale t=s := by
    unfold scale
    rw [←hU,hS]
  have hs0 : 0 < s := by rw [←hscl]; exact (scale_range ht).1
  have hleft : 0 < s-B := by
    rw [←hband0]
    exact bandClock_pos_of_pos (by omega) (by norm_num) (by norm_num) ht
  have hB0 : 0 ≤ B := by
    rw [hB,huv,hRv]
    have hv0 : 0 ≤ v := by rw [hv]; exact (Real.exp_pos _).le
    have hv1 : v ≤ 1 := by rw [hv]; exact Real.exp_le_one_iff.mpr (by linarith)
    have hv4 : v^4 ≤ 1 := by
      calc
        v^4 ≤ 1^4 := pow_le_pow_left₀ hv0 hv1 4
        _ = 1 := by norm_num
    have hpow : v^6 ≤ v^2 := by
      have h := mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hv4)
      nlinarith
    nlinarith
  have hright : 0 < s+B/2 := by linarith [hs0,hB0]
  have hden : 0 < (s-B)*(s+B/2) := mul_pos hleft hright
  have hdamp : Chord.damp 3 = 5 := by norm_num [Chord.damp,order]
  have hexp5 : Real.exp (-(Chord.damp 3)*t) = v^5 := by
    calc
      Real.exp (-(Chord.damp 3)*t) = Real.exp (-(5:ℝ)*t) := by rw [hdamp]
      _ = Real.exp (-t)^5 := (d3a_exp_power t 5).symm
      _ = v^5 := by rw [←hv]
  have hW : Real.exp (-(Chord.damp 3)*t)-R = (1/order 3)*M := by
    rw [hexp5,hRv,hM]
    norm_num [order]
    ring
  have hdiff : diffusivity μ i-1=(1/order 3)*(1-T) := by
    have hq : order 3=2 := by norm_num [order]
    rw [diffusivity,hT,hq]
    ring
  have hmean : Chord.meanWidth μ t i=s+(1/order 3)*M*(1-T) := by
    rw [Chord.meanWidth,Chord.angularWidth,Chord.offset,hscl,←hR,hW,hdiff]
    norm_num [order]
    ring
  have hci : chordInfo μ 0 ((3:ℝ)/order 3) t i =
      (s-B/2+(1/order 3)*M*(T-1))/((s-B)*(s+B/2)) := by
    unfold chordInfo
    rw [hband0,hbandTop,hmean]
    norm_num [order]
    ring
  have hM0 : 0 ≤ M := by
    rw [hM]
    have hv0 : 0 ≤ v := by rw [hv]; exact (Real.exp_pos _).le
    have hv1 : v ≤ 1 := by rw [hv]; exact Real.exp_le_one_iff.mpr (by linarith)
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (sub_nonneg.mpr hv1)
  have hcoef : (1/order 3)*(T-1) ≤ 1 := by
    have hq : order 3=2 := by norm_num [order]
    rw [hq]
    nlinarith [hTle]
  have hnum : s-B/2+(1/order 3)*M*(T-1) ≤ s-B/2+M := by
    have hmul := mul_le_mul_of_nonneg_right hcoef hM0
    nlinarith [hmul]
  rw [hci,hL]
  apply (div_le_div_iff₀ hden hden).2
  exact mul_le_mul_of_nonneg_right hnum hden.le

/-- The finite-time directional estimate for the genuine three-dimensional
regularized flow, with no auxiliary trajectory hypothesis. -/
theorem actual_slice_cost {ν : Curve 3} (hv : MomentFlow ν) {t : ℝ}
    (ht : 0 < t) (n : ℕ) (hr : Regular (flowLog ν (regR n) (regS n) t))
    (hs : 1131/2500 ≤ scale t) : sliceCost ν n t ≤ 4/3 := by
  have : NeZero 3 := ⟨by omega⟩
  let v := Real.exp (-t)
  let u := v^2
  let s := d3S v
  let R := thermalFactor 3 t
  let B := d3B v
  let M := d3M v
  let L := d3L v
  let T : Fin 3 → ℝ := sourceTemperature ν n
  let I : Fin 3 → ℝ := fun i => info (flowLog ν (regR n) (regS n) t) i
  have hV : v = Real.exp (-t) := rfl
  have hv2 : Real.exp (-2*t)=Real.exp (-t)^2 := by
    calc
      Real.exp (-2*t)=Real.exp ((-t)+(-t)) := by congr 1; ring
      _=Real.exp (-t)*Real.exp (-t) := by rw [Real.exp_add]
      _=Real.exp (-t)^2 := by ring
  have hU : u = Real.exp (-2*t) := by
    calc
      u=v^2 := rfl
      _=Real.exp (-t)^2 := by rw [←hV]
      _=Real.exp (-2*t) := hv2.symm
  have hS : s = 1-u := by dsimp [s,u,d3S]
  have hR : R = thermalFactor 3 t := rfl
  have hRv : R=v^6 := by
    have hh : Real.exp (-t)^6=Real.exp (-6*t) := by
      convert d3a_exp_power t 6 using 1
    have hrate : relaxationRate 3=6 := by norm_num [relaxationRate,order]
    calc
      R=thermalFactor 3 t := hR
      _=Real.exp (-6*t) := by rw [thermalFactor,hrate]
      _=Real.exp (-t)^6 := hh.symm
      _=v^6 := by rw [←hV]
  have hB : B = (u-R)/2 := by
    dsimp [B,d3B]
    rw [show u=v^2 by rfl,hRv]
  have hM : M=2*v^5*(1-v) := by rfl
  have hL : L=(s-B/2+M)/((s-B)*(s+B/2)) := by
    dsimp [L,d3L,d3Den,s,B,M]
  have hscale : scale t = 1-v^2 := by
    calc
      scale t = 1-Real.exp (-2*t) := rfl
      _ = 1-Real.exp (-t)^2 := by rw [hv2]
      _ = 1-v^2 := by rw [←hV]
  have hscl : scale t=s := by
    rw [hscale]
    dsimp [s,d3S]
  have hv0 : 0 ≤ v := by rw [hV]; exact (Real.exp_pos _).le
  have hvle : v ≤ 149/200 := by
    have hsq : v^2 ≤ (37/50)^2 := by rw [hscale] at hs; nlinarith [hs]
    by_contra hn
    have hgt : 37/50 < v := lt_trans (by norm_num) (lt_of_not_ge hn)
    have hvpos : 0 < v := lt_trans (by norm_num) hgt
    have hp := mul_lt_mul_of_pos_right hgt hvpos
    nlinarith [hsq]
  have hconstants := d3_chord_constants hv0 hvle
  obtain ⟨hA,hA1,hSpos,hSA,hDen,hLsmall,hlin⟩ := hconstants
  have hLlower : 1/d3A v ≤ d3L v :=
    (one_div_le_one_div_of_le hSpos hSA).trans hLsmall
  have hvreg : MomentFlow (regularPath ν n) := regularPath_flow hv n
  let μ := regularPath ν n 0
  have hμ : Standard μ := by dsimp [μ]; exact hvreg.normal 0 le_rfl
  have hδ : MinDiffusion μ 0 :=
    ⟨le_rfl,by norm_num,fun i => (hμ.diffusivity_nonneg (by omega) i)⟩
  obtain ⟨hlo,hhi,hmax⟩ := chord_top (by omega) hμ hδ
  have hcap := chord_measure_test hvreg (μ:=μ) rfl hδ hlo hhi hmax ht
  have hTeq (i : Fin 3) : diagonal μ i = T i := by
    dsimp [μ,T]
    exact regularPath_temp hv n i
  have hTle (i : Fin 3) : T i ≤ 3 := by
    rw [←hTeq i]
    exact hμ.second_bound i
  have hsource := physical_signed_source (by omega) hv ht.le n hr
  obtain ⟨hT0,hTsum,hIlower,_⟩ := hsource
  have hI (i : Fin 3) : 1/(d3A v+(1-d3A v)*T i) ≤ I i := by
    have hRv : R=v^6 := by
      have hh : Real.exp (-t)^6=Real.exp (-6*t) := by
        convert d3a_exp_power t 6 using 1
      have hrate : relaxationRate 3=6 := by norm_num [relaxationRate,order]
      calc
        R=thermalFactor 3 t := hR
        _=Real.exp (-6*t) := by rw [thermalFactor,hrate]
        _=Real.exp (-t)^6 := hh.symm
        _=v^6 := by rw [←hV]
    have heq : d3A v+(1-d3A v)*T i=1-R+R*T i := by
      rw [d3A,hRv]
      ring
    rw [heq]
    simpa [I,T] using hIlower i
  have hI' (i : Fin 3) : I i ≤ d3L v := by
    have hc : chordInfo μ 0 ((3:ℝ)/order 3) t i ≤ d3L v := by
      exact actual_chord_bound ht hV hU hS hR hB hM hL (hTeq i) (hTle i)
    have hp : Prepared (flowLog ν (regR n) (regS n) t) :=
      ⟨hr.smooth,hr.velocity,hr.score,hr.hess,hr.spin,hr.grad⟩
    have heq : law (flowLog ν (regR n) (regS n) t)=regularPath ν n t := by
      change law (logMix (ν t) (regR n) (regS n)) =
        densityMeasure (mix (ν t) (regR n) (regS n))
      exact (hv.normal t ht.le).measure_mix (regR n) (rescaling_reg n).2.1 |>.symm
    have : IsProbabilityMeasure (ν t) := (hv.normal t ht.le).prob
    have : IsProbabilityMeasure (law (flowLog ν (regR n) (regS n) t)) :=
      prob_logMix (μ := ν t) (r := regR n) (s := regS n) (rescaling_reg n).2.1
    have hinfo := compact_score_test_bound hp i _ (fun φ hφ hc => by
      rw [heq]
      exact hcap i φ hφ hc)
    exact hinfo.trans hc
  have hlin' : 3*d3A v+5/2*(1-d3A v) ≤
      d3Slope (d3A v) (d3L v)*(d3A v)^2 := hlin
  have hsourceBound := d3_source_bound hv0 hvle T I hT0 hTsum hI hI' hLlower hlin'
  have hthermal : thermalFactor 3 t*Real.exp (2*t)^2=v^2 := by
    have he2 : Real.exp (2*t)^2=Real.exp (4*t) := by
      calc
        Real.exp (2*t)^2=Real.exp (2*t)*Real.exp (2*t) := by ring
        _=Real.exp (2*t+2*t) := by rw [←Real.exp_add]
        _=Real.exp (4*t) := by congr 1; ring
    calc
      thermalFactor 3 t*Real.exp (2*t)^2 =
          Real.exp (-(6:ℝ)*t)*Real.exp (4*t) := by
            rw [thermalFactor,he2]
            norm_num [relaxationRate,order]
      _=Real.exp (-2*t) := by rw [←Real.exp_add]; congr 1; ring
      _=Real.exp (-t)^2 := (d3a_exp_power t 2).symm
      _=v^2 := by rw [←hV]
  have hAxis (i : Fin 3) :
      loadAxis ν n t i=(3/2)*v^2*s^2*I i := by
    unfold loadAxis
    rw [hthermal,hscl]
    norm_num [order]
    simp [I]
  have hload := signed_load hv ht n hr
  have hloadEq : (∑ i, (3*T i-5/2)*loadAxis ν n t i) =
      2*((3/4)*v^2*s^2*(∑ i, (3*T i-5/2)*I i)) := by
    calc
      (∑ i, (3*T i-5/2)*loadAxis ν n t i) =
          ∑ i, ((3/2)*v^2*s^2)*((3*T i-5/2)*I i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hAxis i]
            ring
      _=((3/2)*v^2*s^2)*(∑ i, (3*T i-5/2)*I i) := by rw [Finset.mul_sum]
      _=2*((3/4)*v^2*s^2*(∑ i, (3*T i-5/2)*I i)) := by ring
  have hcost : sliceCost ν n t ≤ (3/4)*v^2*s^2*(∑ i, (3*T i-5/2)*I i) := by
    have hq : 0 < order 3 := by norm_num [order]
    apply le_of_mul_le_mul_left _ hq
    calc
      order 3*sliceCost ν n t ≤ ∑ i, (3*T i-5/2)*loadAxis ν n t i := hload
      _=order 3*((3/4)*v^2*s^2*(∑ i, (3*T i-5/2)*I i)) := by
        rw [hloadEq]
        norm_num [order]
  have hsourceBound' : (3/4)*v^2*s^2*(∑ i, (3*T i-5/2)*I i) < 4/3 := by
    simpa [s] using hsourceBound
  exact le_of_lt (lt_of_le_of_lt hcost hsourceBound')

/-- Every actual three-dimensional MomentFlow continues its d+1 cap once
the scale reaches the certified late band. -/
theorem actual_continue {ν : Curve 3} (hv : MomentFlow ν) {a b : ℝ}
    (ha : 0<a) (hab : a≤b) (hs : 1131/2500 ≤ scale a)
    (hi : ScaledD ν a ≤ 4) : ScaledD ν b ≤ 4 := by
  have hi' : ScaledD ν a ≤ (3:ℝ)+1 := by nlinarith [hi]
  have hcont : ScaledD ν b ≤ (3:ℝ)+1 :=
    slice_continue hv ha hab hi' (fun x hx n hr => by
      have hxpos : 0 < x := ha.trans_le hx.1
      have hsx : 1131/2500 ≤ scale x := hs.trans (scale_order.mpr hx.1)
      have hc : sliceCost ν n x ≤ 4/3 := actual_slice_cost hv hxpos n hr hsx
      norm_num at hc ⊢
      exact hc)
  nlinarith [hcont]

/-- The same continuation for every normalized weak three-dimensional
curve, using only its actual endpoint cap. -/
theorem actual_continue_weak {ν : Curve 3} (hw : Weak ν) (hn : Normalized (ν 0))
    {a b : ℝ} (ha : 0<a) (hab : a≤b) (hs : 1131/2500 ≤ scale a)
    (hi : ScaledD ν a ≤ 4) : ScaledD ν b ≤ 4 := by
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hv := P.standard_path zero_lt_one hw hP
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp ha).2] at hi
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp (ha.trans_le hab)).2]
  exact actual_continue hv ha hab hs hi

end FastLateD3
end
end Landau.Sharp
