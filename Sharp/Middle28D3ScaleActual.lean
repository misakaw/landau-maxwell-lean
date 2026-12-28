module
public import Sharp.Middle28D3Scale
public import Sharp.LowerTime

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval BigOperators
open Landau.Dynamics Landau.Velocity.Atom
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FastLateD3ScaleActual

open FastLateD3Scale

private theorem chord_upper_formula {μ : Measure (Space 3)} {t d : ℝ} {i : Fin 3}
    (ht : 0<t) (_hvlo : 37/50≤Real.exp (-t))
    (hd0 : 0≤d) (hd1 : d≤1)
    (hTle : diagonal μ i≤3-2*d) :
    chordInfo μ d ((3:ℝ)/order 3) t i≤upperVar d (Real.exp (-t)) := by
  have : NeZero 3 := ⟨by omega⟩
  let v:=Real.exp (-t)
  let u:=v^2
  let s:=sVal v
  let R:=thermalFactor 3 t
  let B:=bVal v
  let M:=mVal v
  let T:=diagonal μ i
  have hV : v=Real.exp (-t):=rfl
  have hU : u=Real.exp (-2*t):=by
    rw [show -2*t=(-t)+(-t) by ring,Real.exp_add]
    ring
  have hRv : R=v^6:=by
    have hrate : relaxationRate 3=6:=by norm_num [relaxationRate,order]
    calc
      R=thermalFactor 3 t:=rfl
      _=Real.exp (-6*t):=by rw [thermalFactor,hrate]
      _=Real.exp (-t)^6:=by
        rw [show -6*t=6*(-t) by ring]
        rw [show Real.exp (6*(-t))=Real.exp (-t)^6 by
          rw [←Real.exp_natCast_mul];push_cast;rfl]
      _=v^6:=by rw [←hV]
  have hS : s=1-u:=by dsimp [s,u,sVal]
  have hscale : scale t=s:=by
    unfold scale
    rw [←hU,←hS]
  have hR : R=thermalFactor 3 t:=rfl
  have hB : B=(u-R)/2:=by
    dsimp [B,bVal]
    rw [show u=v^2 by rfl,hRv]
  have hM : M=2*v^5*(1-v):=rfl
  have hfc : fisherClock 3 t=s-B:=by
    rw [fisherClock,←hU,←hR,←hS]
    norm_num [order]
    rw [←hB]
  have hbandLo : bandClock 3 d t=s-(1-d)*B:=by
    have hIso : 1-Real.exp (-2*t)=s:=by rw [←hU,←hS]
    rw [bandClock,hfc,hIso]
    ring
  have hdrift : Chord.driftWidth 3 t=B:=by
    rw [Chord.driftWidth_eq,←hU,←hR]
    norm_num [order]
    rw [←hB]
  have htop : (3:ℝ)/order 3=1+1/2:=by norm_num [order]
  have hbandHi : bandClock 3 ((3:ℝ)/order 3) t=s+B/2:=by
    rw [Chord.band_expansion,hfc,htop,hdrift]
    ring
  have hspos : 0<s:=by rw [←hscale];exact (scale_range ht).1
  have hB0 : 0≤B:=by
    rw [hB]
    have hv0 : 0≤v:=(Real.exp_pos _).le
    have hv1 : v≤1:=by rw [hV];exact Real.exp_le_one_iff.mpr (by linarith)
    have hv6 : v^6≤v^2:=by
      have h4 : v^4≤1:=by nlinarith [sq_nonneg (v^2)]
      nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr h4)]
    nlinarith
  have hdenL : 0<s-(1-d)*B:=by
    rw [←hbandLo]
    exact bandClock_pos_of_pos (by omega) hd0 hd1 ht
  have hdenU : 0<s+B/2:=by linarith
  have hden : 0<(s-(1-d)*B)*(s+B/2):=mul_pos hdenL hdenU
  have hdamp : Chord.damp 3=5:=by norm_num [Chord.damp,order]
  have hexp5 : Real.exp (-(Chord.damp 3)*t)=v^5:=by
    calc
      Real.exp (-(Chord.damp 3)*t)=Real.exp (-5*t):=by rw [hdamp]
      _=Real.exp (-t)^5:=by
        rw [show -5*t=5*(-t) by ring]
        rw [show Real.exp (5*(-t))=Real.exp (-t)^5 by
          rw [←Real.exp_natCast_mul];push_cast;rfl]
      _=v^5:=by rw [←hV]
  have hW : Real.exp (-(Chord.damp 3)*t)-R=(1/order 3)*M:=by
    rw [hexp5,hRv,hM]
    norm_num [order]
    ring
  have hdiff : diffusivity μ i-1=(1/order 3)*(1-T):=by
    rw [diffusivity]
    norm_num [order]
    ring
  have hmean : Chord.meanWidth μ t i=s+(1/order 3)*M*(1-T):=by
    rw [Chord.meanWidth,Chord.angularWidth,Chord.offset,hscale,←hR,hW,hdiff]
    norm_num [order]
    ring
  have hci : chordInfo μ d ((3:ℝ)/order 3) t i=
      (s+(d-1/2)*B+(1/2)*M*(T-1))/((s-(1-d)*B)*(s+B/2)):=by
    unfold chordInfo
    rw [hbandLo,hbandHi,hmean]
    norm_num [order]
    ring
  have hM0 : 0≤M:=by
    rw [hM]
    have hv0 : 0≤v:=(Real.exp_pos _).le
    have hv1 : v≤1:=by rw [hV];exact Real.exp_le_one_iff.mpr (by linarith)
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hv0 _))
      (sub_nonneg.mpr hv1)
  have hcoef : (1/2)*(T-1)≤1-d:=by nlinarith [hTle]
  have hnum : s+(d-1/2)*B+(1/2)*M*(T-1)≤
      s+(d-1/2)*B+(1-d)*M:=by
    have hmul:=mul_le_mul_of_nonneg_right hcoef hM0
    nlinarith [hmul]
  have hdenEq : (s-(1-d)*B)*(s+B/2)=aVar d (Real.exp (-t))*uVal (Real.exp (-t)):=by
    rw [←hV]
    rfl
  have hnumEq : s+(d-1/2)*B+(1-d)*M=nVar d (Real.exp (-t)):=by
    rw [←hV]
    rfl
  have hden' : 0<aVar d (Real.exp (-t))*uVal (Real.exp (-t)):=by
    rw [←hdenEq]
    exact hden
  rw [hci,upperVar]
  rw [div_le_div_iff₀ hden hden']
  rw [hdenEq,←hnumEq]
  exact mul_le_mul_of_nonneg_right hnum hden'.le

private theorem exp_lower_gate {t : ℝ}
    (ht : t≤-Real.log (37/50)) : 37/50≤Real.exp (-t) := by
  have hlog : Real.log (37/50)<0:=Real.log_neg (by norm_num) (by norm_num)
  have he : Real.log (37/50)≤-t:=by linarith
  have hh:=Real.exp_le_exp.mpr he
  rw [Real.exp_log (by norm_num : 0<(37/50:ℝ))] at hh
  exact hh

/-- Actual d=3 slice estimate, with the lower diffusivity retained as a
    parameter and tied to the current time scale. -/
theorem actual_slice_cost_scale {ν : Curve 3} (hv : MomentFlow ν)
    {d t : ℝ} (hδ : MinDiffusion (ν 0) d)
    (hdscale : (9/4)*scale t≤d) (ht : 0<t)
    (n : ℕ) (hr : Regular (flowLog ν (regR n) (regS n) t))
    (hvlo : 37/50≤Real.exp (-t)) : sliceCost ν n t≤4/3 := by
  have : NeZero 3:=⟨by omega⟩
  let v:=Real.exp (-t)
  let u:=v^2
  let s:=sVal v
  let R:=thermalFactor 3 t
  let B:=bVal v
  let M:=mVal v
  let T:Fin 3→ℝ:=sourceTemperature ν n
  let I:Fin 3→ℝ:=fun i=>info (flowLog ν (regR n) (regS n) t) i
  have hV : v=Real.exp (-t):=rfl
  have hv2 : Real.exp (-2*t)=Real.exp (-t)^2:=by
    rw [show -2*t=(-t)+(-t) by ring,Real.exp_add]
    ring
  have hU : u=Real.exp (-2*t):=by rw [hv2]
  have hS : s=1-u:=by rfl
  have hR : R=thermalFactor 3 t:=rfl
  have hRv : R=v^6:=by
    have hrate : relaxationRate 3=6:=by norm_num [relaxationRate,order]
    calc
      R=thermalFactor 3 t:=hR
      _=Real.exp (-6*t):=by rw [thermalFactor,hrate]
      _=Real.exp (-t)^6:=by
        rw [show -6*t=6*(-t) by ring]
        rw [show Real.exp (6*(-t))=Real.exp (-t)^6 by
          rw [←Real.exp_natCast_mul];push_cast;rfl]
      _=v^6:=by rw [←hV]
  have hB : B=(u-R)/2:=by dsimp [B,bVal];rw [show u=v^2 by rfl,hRv]
  have hM : M=2*v^5*(1-v):=rfl
  have hv1 : v<1:=by rw [hV];exact Real.exp_lt_one_iff.mpr (by linarith)
  have hscl : scale t=s:=by
    unfold scale
    rw [hv2]
    rfl
  have hvreg : MomentFlow (regularPath ν n):=regularPath_flow hv n
  let μ:=regularPath ν n 0
  have hμ : Standard μ:=by dsimp [μ];exact hvreg.normal 0 le_rfl
  have hTeq (i : Fin 3) : diagonal μ i=T i:=by
    dsimp [μ,T]
    exact regularPath_temp hv n i
  have hδμ : MinDiffusion μ d:=by
    simpa [μ] using (min_regular hv hδ n)
  obtain ⟨hT0,hTsum,hIlower,_⟩ :=
    physical_signed_source (by omega) hv ht.le n hr
  have hTmax (i : Fin 3) : T i≤3:=by
    have hsingle:=Finset.single_le_sum (f:=T) (fun j _=>hT0 j) (Finset.mem_univ i)
    exact hsingle.trans_eq hTsum
  have hI0 (i : Fin 3) : 0≤I i:=by
    dsimp [I]
    exact energy_nonneg _ _
  have hIbase (i : Fin 3) : 1/(1-v^6+v^6*T i)≤I i:=by
    have heq : 1-R+R*T i=1-v^6+v^6*T i:=by rw [hRv]
    rw [←heq]
    simpa [I] using hIlower i
  obtain ⟨hβ,hTop,hMax⟩:=chord_top (by omega) hμ hδμ
  have hTest (i : Fin 3) : TestCap (regularPath ν n t) i
      (chordInfo μ d ((3:ℝ)/order 3) t i):=by
    exact chord_measure_test hvreg (μ:=μ) rfl hδμ hβ hTop hMax ht i
  have hTle (i : Fin 3) : T i≤3-2*d:=by
    have hdi:=hδμ.2.2 i
    rw [diffusivity,hTeq i] at hdi
    norm_num [order] at hdi
    linarith
  have hIupper (i : Fin 3) : I i≤upperVar d v:=by
    have hdiag : diagonal μ i≤3-2*d:=by rw [hTeq i];exact hTle i
    have hc:=chord_upper_formula ht hvlo hδμ.1 hδμ.2.1
      (μ:=μ) (i:=i) (d:=d) (hTle:=hdiag)
    have hp : Prepared (flowLog ν (regR n) (regS n) t):=
      ⟨hr.smooth,hr.velocity,hr.score,hr.hess,hr.spin,hr.grad⟩
    have heq : law (flowLog ν (regR n) (regS n) t)=regularPath ν n t:=by
      change law (logMix (ν t) (regR n) (regS n))=
        densityMeasure (mix (ν t) (regR n) (regS n))
      exact (hv.normal t ht.le).measure_mix (regR n) (rescaling_reg n).2.1 |>.symm
    have : IsProbabilityMeasure (ν t):=(hv.normal t ht.le).prob
    have : IsProbabilityMeasure (law (flowLog ν (regR n) (regS n) t)):=
      prob_logMix (μ:=ν t) (r:=regR n) (s:=regS n) (rescaling_reg n).2.1
    have hinfo:=compact_score_test_bound hp i _ (fun φ hφ hc=>by
      rw [heq]
      exact hTest i φ hφ hc)
    exact hinfo.trans hc
  have hscaleEq : scale t=sVal v:=by simpa [s] using hscl
  have hdscale' : (9/4)*sVal v≤d:=by rw [←hscaleEq];exact hdscale
  have hsource:=source_bound hvlo hv1 hδμ.1 hδμ.2.1 hdscale'
      T I hT0 hTsum hTmax hI0 hIbase hIupper
  have hthermal : thermalFactor 3 t*Real.exp (2*t)^2=v^2:=by
    have he2 : Real.exp (2*t)^2=Real.exp (4*t):=by
      calc
        Real.exp (2*t)^2=Real.exp (2*t)*Real.exp (2*t):=by ring
        _=Real.exp (2*t+2*t):=by rw [←Real.exp_add]
        _=Real.exp (4*t):=by congr 1;ring
    calc
      thermalFactor 3 t*Real.exp (2*t)^2=
          Real.exp (-(6:ℝ)*t)*Real.exp (4*t):=by
            rw [thermalFactor,he2]
            norm_num [relaxationRate,order]
      _=Real.exp (-2*t):=by rw [←Real.exp_add];congr 1;ring
      _=Real.exp (-t)^2:=hv2
      _=v^2:=by rw [←hV]
  have hAxis (i : Fin 3) : loadAxis ν n t i=(3/2)*v^2*s^2*I i:=by
    unfold loadAxis
    rw [hthermal,hscl]
    norm_num [order]
    simp [I]
  have hload:=signed_load hv ht n hr
  have hloadEq : (∑ i,(3*T i-5/2)*loadAxis ν n t i)=
      2*((3/4)*v^2*s^2*(∑ i,(3*T i-5/2)*I i)):=by
    calc
      (∑ i,(3*T i-5/2)*loadAxis ν n t i)=
          ∑ i,((3/2)*v^2*s^2)*((3*T i-5/2)*I i):=by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hAxis i]
        ring
      _=((3/2)*v^2*s^2)*(∑ i,(3*T i-5/2)*I i):=by rw [Finset.mul_sum]
      _=2*((3/4)*v^2*s^2*(∑ i,(3*T i-5/2)*I i)):=by ring
  have hcost : sliceCost ν n t≤(3/4)*v^2*s^2*(∑ i,(3*T i-5/2)*I i):=by
    have hq : 0<order 3:=by norm_num [order]
    apply le_of_mul_le_mul_left _ hq
    calc
      order 3*sliceCost ν n t≤∑ i,(3*T i-5/2)*loadAxis ν n t i:=hload
      _=order 3*((3/4)*v^2*s^2*(∑ i,(3*T i-5/2)*I i)):=by
        rw [hloadEq]
        norm_num [order]
  exact le_of_lt (lt_of_le_of_lt hcost (by simpa [s] using hsource))

/-- For every actual d=3 moment flow, a time-dependent lower diffusivity
    of `(9/4) scale(t)` gives the sharp `d+1` cap through the short-time gate. -/
theorem cap_at_scale {ν : Curve 3} (hv : MomentFlow ν) {k : Fin 3} {t : ℝ}
    (ht : t∈Set.Ioc 0 (-Real.log (37/50)))
    (hδ : MinDiffusion (ν 0) (diffusivity (ν 0) k))
    (hdscale : (9/4)*scale t≤diffusivity (ν 0) k) : ScaledD ν t≤4 := by
  have htpos : 0<t:=ht.1
  let d:=diffusivity (ν 0) k
  have hδ' : MinDiffusion (ν 0) d:=by simpa [d] using hδ
  have hsTarget : scale t≤1131/2500:=by
    have he : scale (-Real.log (37/50))=1131/2500:=FastLateD3Min.gate_scale
    exact (scale_order.mpr ht.2).trans_eq he
  have hcap : ScaledD ν t≤3+1:=cost_criterion hv htpos (k:=1) (by norm_num) (by
    intro x hx hxt n M U Y hreg hvalue
    have hsx : scale x≤scale t:=(scale_order.mpr hxt)
    have hdscaleX : (9/4)*scale x≤d:=by dsimp [d];nlinarith [hdscale]
    have hsx' : scale x≤1131/2500:=hsx.trans hsTarget
    have hxgate : x≤-Real.log (37/50):=hxt.trans ht.2
    have hvlo : 37/50≤Real.exp (-x):=exp_lower_gate hxgate
    have hslice:=actual_slice_cost_scale hv hδ' hdscaleX hx n hreg hvlo
    dsimp only [sliceCost,sliceValue,M,U,Y] at hslice ⊢
    nlinarith [hslice,hvalue])
  nlinarith [hcap]

end FastLateD3ScaleActual
end
end Landau.Sharp
