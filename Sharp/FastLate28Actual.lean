module
public import Sharp.FastLate28
public import Sharp.SmoothCore
public import Sharp.ChordTransport
public import Sharp.ChordWidths
public import Sharp.ChordModes
public import Sharp.SliceContinue
public import Sharp.NarrowCutoff

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- The chord cap for the actual regularized flow, expressed in the
temperature coordinates used by `physical_signed_source`. -/
private theorem fastLate_actual_chord_bound {d : ℕ} (hd : 4 ≤ d)
    {μ : Measure (Space d)} {i : Fin d} {t u s β R B M L T : ℝ}
    (ht : 0 < t) (hU : u = Real.exp (-2*t)) (hS : s = 1-u)
    (hβ : β = 1/order d) (hR : R = thermalFactor d t)
    (hB : B = (u-R)/(1+2*β))
    (hM : M = u^2*Real.exp (-2*β*t)*(1-Real.exp (-2*β*t))/β)
    (hL : L = (s+β*B-B+M)/((s-B)*(s+β*B)))
    (hT : diagonal μ i = T) (hT' : T ≤ (d:ℝ)) :
    chordInfo μ 0 ((d:ℝ)/order d) t i ≤ L := by
  have hq : 0 < order d := order_pos (by omega)
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hqβ : order d*β = 1 := by rw [hβ]; field_simp
  have htop : (d:ℝ)/order d = 1+β := by
    rw [hβ]
    field_simp
    unfold order
    ring
  have hu0 : 0 < u := by rw [hU]; exact Real.exp_pos _
  have hu1 : u ≤ 1 := by
    rw [hU]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hrate : relaxationRate d = 4+4*β := by
    rw [relaxationRate,hβ]
    have hq' : (d:ℝ)=order d+1 := by unfold order; ring
    rw [hq']
    field_simp [ne_of_gt hq]
  have hRexp : thermalFactor d t =
      Real.exp (-2*t)^2*Real.exp (-4*β*t) := by
    rw [thermalFactor,hrate]
    rw [show -(4+4*β)*t=(-4*t)+(-4*β*t) by ring,Real.exp_add]
    have hu2 : Real.exp (-4*t)=Real.exp (-2*t)^2 := by
      calc
        Real.exp (-4*t) = Real.exp ((-2*t)+(-2*t)) := by congr 1; ring
        _ = Real.exp (-2*t)*Real.exp (-2*t) := by rw [Real.exp_add]
        _ = Real.exp (-2*t)^2 := by ring
    rw [hu2]
  have hRfast : R = u^2*Real.exp (-4*β*t) := by
    rw [hR,hRexp,←hU]
  have hRle : R ≤ u := by
    rw [hRfast,hU]
    have h₁ : Real.exp (-4*β*t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hβ0.le ht.le])
    have huSq : (Real.exp (-2*t))^2 ≤ Real.exp (-2*t) := by
      have he0 : 0 ≤ Real.exp (-2*t) := (Real.exp_pos _).le
      have he1 : Real.exp (-2*t) ≤ 1 := by rw [←hU]; exact hu1
      nlinarith
    calc
      Real.exp (-2*t)^2 * Real.exp (-4*β*t) ≤ Real.exp (-2*t)^2 * 1 :=
        mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
      _ ≤ Real.exp (-2*t) := by simpa using huSq
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact div_nonneg (by linarith) (by positivity)
  have hfc : fisherClock d t = s-B := by
    rw [fisherClock,←hU,←hR,hB,hS]
    rw [hβ]
    ring
  have hband0 : bandClock d 0 t = s-B := by
    simpa [bandClock] using hfc
  have hdrift : Chord.driftWidth d t = B := by
    rw [Chord.driftWidth_eq,←hU,←hR,hB,hβ]
    ring
  have hbandTop : bandClock d ((d:ℝ)/order d) t = s+β*B := by
    rw [Chord.band_expansion,hfc,htop,hdrift]
    ring
  have hden : 0 < (s-B)*(s+β*B) := by
    have hleft : 0 < s-B := by
      rw [← hband0]
      exact bandClock_pos_of_pos (by omega) (by norm_num) (by norm_num) ht
    have hs0 : 0 < s := by rw [hS]; linarith
    have hright : 0 < s+β*B := by positivity
    exact mul_pos hleft hright
  have hdamp : Chord.damp d = 4+2*β := by
    unfold Chord.damp
    rw [hβ]
    ring
  have hExpLow : Real.exp (-(4+2*β)*t) = u^2*Real.exp (-2*β*t) := by
    have hu2 : u^2 = Real.exp (-4*t) := by
      calc
        u^2 = Real.exp (-2*t) * Real.exp (-2*t) := by rw [hU]; ring
        _ = Real.exp ((-2*t)+(-2*t)) := by rw [Real.exp_add]
        _ = Real.exp (-4*t) := by congr 1; ring
    have he : Real.exp (-(4+2*β)*t) =
        Real.exp (-4*t)*Real.exp (-2*β*t) := by
      rw [show -(4+2*β)*t=(-4*t)+(-2*β*t) by ring,← Real.exp_add]
    rw [hu2]
    exact he
  have hW : Real.exp (-(Chord.damp d)*t)-R = β*M := by
    have hexpβ : Real.exp (-4*β*t)=Real.exp (-2*β*t)^2 := by
      calc
        Real.exp (-4*β*t) = Real.exp ((-2*β*t)+(-2*β*t)) := by congr 1; ring
        _ = Real.exp (-2*β*t)*Real.exp (-2*β*t) := by rw [Real.exp_add]
        _ = Real.exp (-2*β*t)^2 := by ring
    rw [hdamp,hExpLow,hRfast,hM,hexpβ]
    field_simp [ne_of_gt hβ0]
  have hdiff : diffusivity μ i-1 = β*(1-T) := by
    rw [diffusivity,hT,hβ]
    rw [show order d = (d:ℝ)-1 by rfl]
    have hdreal : (4:ℝ) ≤ d := by exact_mod_cast hd
    have hden : (d:ℝ)-1 ≠ 0 := by linarith
    field_simp [hden]; ring
  have hmean : Chord.meanWidth μ t i = s+β*M*(1-T) := by
    have hscl : scale t = s := by rw [scale,←hU,hS]
    rw [Chord.meanWidth,Chord.angularWidth,Chord.offset,hscl,←hR,hW,hdiff]
    calc
      s+order d*(β*M)*(β*(1-T)) = s+(order d*β)*(β*M)*(1-T) := by ring
      _ = s+β*M*(1-T) := by rw [hqβ]; ring
  have hci : chordInfo μ 0 ((d:ℝ)/order d) t i =
      (s+(β-1)*B+β*M*(T-1))/((s-B)*(s+β*B)) := by
    unfold chordInfo
    rw [hband0,hbandTop,hmean]
    ring
  have hM0 : 0 ≤ M := by
    rw [hM]
    apply div_nonneg _ hβ0.le
    apply mul_nonneg (by positivity)
    apply sub_nonneg.mpr
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hβ0.le ht.le])
  have hcoef : β*(T-1) ≤ 1 := by
    have hqeq : order d=(d:ℝ)-1 := rfl
    rw [hβ]
    calc
      (1/order d)*(T-1) = (T-1)/order d := by ring
      _ ≤ 1 := (div_le_iff₀ hq).2 (by rw [hqeq]; linarith)
  have hnum : s+(β-1)*B+β*M*(T-1) ≤ s+β*B-B+M := by
    have hmul := mul_le_mul_of_nonneg_right hcoef hM0
    nlinarith [hmul]
  rw [hci,hL]
  exact div_le_div_of_nonneg_right hnum hden.le

/-- The strengthened late slice estimate is proved on the genuine smoothed
flow. The Fisher upper bound comes from the chord test for the same
regularized initial law, while the source inequality comes from its moment
flow balance. -/
theorem fastLate_actual_slice_cost {d : ℕ} (hd : 4 ≤ d) {ν : Curve d}
    (hv : MomentFlow ν) {t : ℝ} (ht : 0 < t) (n : ℕ)
    (hr : Regular (flowLog ν (regR n) (regS n) t))
    (hs : 4/5 ≤ scale t) : sliceCost ν n t ≤ 1+1/(d:ℝ) := by
  have : NeZero d := ⟨by omega⟩
  have : IsProbabilityMeasure (ν t) := (hv.normal t ht.le).prob
  let u := Real.exp (-2*t)
  let s := scale t
  let β := 1/order d
  let R := thermalFactor d t
  let B := (u-R)/(1+2*β)
  let M := u^2*Real.exp (-2*β*t)*(1-Real.exp (-2*β*t))/β
  let L := (s+β*B-B+M)/((s-B)*(s+β*B))
  let T : Fin d → ℝ := sourceTemperature ν n
  let I : Fin d → ℝ := fun i => info (flowLog ν (regR n) (regS n) t) i
  have hU : u=Real.exp (-2*t) := rfl
  have hS : s=1-u := by dsimp [s,u,scale]
  have hβ : β=1/order d := rfl
  have hR : R=u^2*Real.exp (-4*β*t) := by
    dsimp [R,u,β,thermalFactor,relaxationRate]
    have hq : (d:ℝ)=order d+1 := by unfold order; ring
    have hrate : 4*(d:ℝ)/order d = 4+4*(1/order d) := by
      have hqpos : 0 < order d := order_pos (by omega)
      rw [hq]
      field_simp [ne_of_gt hqpos]
    rw [hrate]
    have hprod : -(4+4*(1/order d))*t = (-4*t)+(-4*(1/order d)*t) := by ring
    rw [hprod,Real.exp_add]
    have hu2 : Real.exp (-2*t)^2=Real.exp (-4*t) := by
      calc
        Real.exp (-2*t)^2 = Real.exp (-2*t)*Real.exp (-2*t) := by ring
        _ = Real.exp ((-2*t)+(-2*t)) := by rw [Real.exp_add]
        _ = Real.exp (-4*t) := by congr 1; ring
    rw [hu2]
  have hthermal : thermalFactor d t = R := rfl
  have hB : B=(u-R)/(1+2*β) := rfl
  have hM : M=u^2*Real.exp (-2*β*t)*(1-Real.exp (-2*β*t))/β := rfl
  have hL : L=(s+β*B-B+M)/((s-B)*(s+β*B)) := rfl
  have hvreg : MomentFlow (regularPath ν n) := regularPath_flow hv n
  let μ := regularPath ν n 0
  have hμ : Standard μ := by dsimp [μ]; exact hvreg.normal 0 le_rfl
  have hδ : MinDiffusion μ 0 :=
    ⟨le_rfl,by norm_num,fun i => (hμ.diffusivity_nonneg (by omega) i)⟩
  obtain ⟨hlo,hhi,hmax⟩ := chord_top (by omega) hμ hδ
  have hcap := chord_measure_test hvreg (μ:=μ) rfl hδ hlo hhi hmax ht
  have : IsProbabilityMeasure (law (flowLog ν (regR n) (regS n) t)) :=
    prob_logMix (μ := ν t) (r := regR n) (s := regS n) (rescaling_reg n).2.1
  have hT (i : Fin d) : diagonal μ i = T i := by
    dsimp [μ,T]
    exact regularPath_temp hv n i
  have hTle (i : Fin d) : T i ≤ (d:ℝ) := by
    rw [← hT i]
    exact hμ.second_bound i
  have hI (i : Fin d) : 1/(1-R+R*T i) ≤ I i := by
    obtain ⟨_,_,hlower,_⟩ := physical_signed_source (by omega) hv ht.le n hr
    simpa [I,T,R,thermalFactor] using hlower i
  have hI' (i : Fin d) : I i ≤ L := by
    have hc : chordInfo μ 0 ((d:ℝ)/order d) t i ≤ L :=
      fastLate_actual_chord_bound hd ht hU hS hβ hthermal hB hM hL (hT i) (hTle i)
    have hp : Prepared (flowLog ν (regR n) (regS n) t) :=
      ⟨hr.smooth,hr.velocity,hr.score,hr.hess,hr.spin,hr.grad⟩
    have heq : law (flowLog ν (regR n) (regS n) t)=regularPath ν n t := by
      change law (logMix (ν t) (regR n) (regS n)) =
        densityMeasure (mix (ν t) (regR n) (regS n))
      exact (hv.normal t ht.le).measure_mix (regR n) (rescaling_reg n).2.1 |>.symm
    have hinfo := compact_score_test_bound hp i _ (fun φ hφ hc => by
      rw [heq]
      exact hcap i φ hφ hc)
    exact hinfo.trans hc
  obtain ⟨hT0,hsum,_,_⟩ := physical_signed_source (by omega) hv ht.le n hr
  have hu5 : u ≤ 1/5 := by
    have hs' : 4/5 ≤ 1-u := by
      dsimp [scale] at hs
      rw [←hU] at hs
      exact hs
    linarith
  have hsource := fastLate_physical_source hd T I hU
    hu5 hβ hR hB hM hL
    hT0 hsum hI hI'
  have hload := signed_load hv ht n hr
  have hq : 0 < order d := order_pos (by omega)
  have hscale : scale t = s := rfl
  have hcoef : ((d:ℝ)/order d)*(thermalFactor d t*Real.exp (2*t)^2)*s^2 =
      order d*((1+β)*β*Real.exp (-4*β*t)*s^2) := by
    rw [hβ,hthermal,hR,hU]
    have htop : (d:ℝ)/order d=1+β := by
      rw [hβ]; field_simp; unfold order; ring
    rw [htop]
    have hsqneg : Real.exp (-2*t)^2=Real.exp (-4*t) := by
      calc
        Real.exp (-2*t)^2 = Real.exp (-2*t)*Real.exp (-2*t) := by ring
        _ = Real.exp ((-2*t)+(-2*t)) := by rw [←Real.exp_add]
        _ = Real.exp (-4*t) := by congr 1; ring
    have hsqpos : Real.exp (2*t)^2=Real.exp (4*t) := by
      calc
        Real.exp (2*t)^2 = Real.exp (2*t)*Real.exp (2*t) := by ring
        _ = Real.exp (2*t+2*t) := by rw [←Real.exp_add]
        _ = Real.exp (4*t) := by congr 1; ring
    rw [hsqneg,hsqpos]
    have hqβ : order d*β=1 := by rw [hβ]; field_simp
    have he : Real.exp (-4*t)*Real.exp (4*t)=1 := by
      rw [←Real.exp_add]
      simp
    calc
      (1+β)*(Real.exp (-4*t)*Real.exp (-4*β*t)*Real.exp (4*t))*s^2 =
          (1+β)*Real.exp (-4*β*t)*(Real.exp (-4*t)*Real.exp (4*t))*s^2 := by ring
      _ = (1+β)*Real.exp (-4*β*t)*s^2 := by rw [he]; ring
      _ = (order d*β)*((1+β)*Real.exp (-4*β*t)*s^2) := by rw [hqβ]; ring
      _ = order d*((1+β)*β*Real.exp (-4*β*t)*s^2) := by ring
  have hloadEq :
      (∑ i, (3*T i-5/2)*loadAxis ν n t i) =
        order d*((1+β)*β*Real.exp (-4*β*t)*s^2*(∑ i, (3*T i-5/2)*I i)) := by
    calc
      (∑ i, (3*T i-5/2)*loadAxis ν n t i) =
          ∑ i, (((d:ℝ)/order d)*(thermalFactor d t*Real.exp (2*t)^2)*s^2)*
            ((3*T i-5/2)*I i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [loadAxis,I,hscale]; ring
      _ = ((d:ℝ)/order d)*(thermalFactor d t*Real.exp (2*t)^2)*s^2 *
            (∑ i, (3*T i-5/2)*I i) := by rw [Finset.mul_sum]
      _ = order d*((1+β)*β*Real.exp (-4*β*t)*s^2*
            (∑ i, (3*T i-5/2)*I i)) := by rw [hcoef]; ring
  have hcost : sliceCost ν n t ≤ (1+β)*β*Real.exp (-4*β*t)*s^2*
      (∑ i, (3*T i-5/2)*I i) := by
    apply le_of_mul_le_mul_left _ hq
    calc
      order d*sliceCost ν n t ≤ ∑ i, (3*T i-5/2)*loadAxis ν n t i := hload
      _ = order d*((1+β)*β*Real.exp (-4*β*t)*s^2*
          (∑ i, (3*T i-5/2)*I i)) := hloadEq
  exact le_of_lt (lt_of_le_of_lt hcost hsource)

/-- Cutoff continuation from scale 4/5 on the actual weak flow; it uses the
same Gaussian regularizations and limit passage as `cutoff_continue`. -/
theorem fast_cutoff_continue {d : ℕ} (hd : 4 ≤ d) {ν : Curve d} (hv : MomentFlow ν)
    {a b : ℝ} (ha : 0<a) (hab : a≤b) (hs : 4/5 ≤ scale a)
    (hi : ScaledD ν a ≤ (d:ℝ)+1) : ScaledD ν b ≤ (d:ℝ)+1 := by
  apply slice_continue hv ha hab hi
  intro x hx n hr
  have hxpos : 0 < x := ha.trans_le hx.1
  have hsx : 4/5 ≤ scale x := hs.trans (scale_order.mpr hx.1)
  exact fastLate_actual_slice_cost hd hv hxpos n hr hsx

/-- The same 4/5 continuation stated directly for the original weak curve.
The only input at the left endpoint is its actual scaled dissipation cap. -/
theorem fast_cutoff_continue_weak {d : ℕ} (hd : 4 ≤ d) {ν : Curve d}
    (hw : Weak ν) (hn : Normalized (ν 0)) {a b : ℝ}
    (ha : 0<a) (hab : a≤b) (hs : 4/5 ≤ scale a)
    (hi : ScaledD ν a ≤ (d:ℝ)+1) : ScaledD ν b ≤ (d:ℝ)+1 := by
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hv := P.standard_path zero_lt_one hw hP
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp ha).2] at hi
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp (ha.trans_le hab)).2]
  exact fast_cutoff_continue hd hv ha hab hs hi

#print axioms fastLate_actual_slice_cost
#print axioms fast_cutoff_continue

end
end Landau.Sharp
