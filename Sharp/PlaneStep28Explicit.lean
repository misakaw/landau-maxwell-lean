module
public import Sharp.PlaneTilt28Increment
public import Sharp.PlanePoint28
public import Sharp.ShiftIso28Compare
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open Landau.Dynamics Landau.Velocity.Atom
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

namespace PlaneTilt

private theorem exp_pow_four (x : ℝ) :
    Real.exp x ^ 4 = Real.exp ((x+x)+(x+x)) := by
  calc
    Real.exp x ^ 4 = (Real.exp x ^ 2) * (Real.exp x ^ 2) := by ring
    _ = Real.exp (x+x) * Real.exp (x+x) := by
      simp only [show Real.exp x ^ 2 = Real.exp (x+x) by
        calc
          Real.exp x ^ 2 = Real.exp x * Real.exp x := by ring
          _ = Real.exp (x+x) := (Real.exp_add x x).symm]
    _ = Real.exp ((x+x)+(x+x)) := (Real.exp_add _ _).symm

theorem bandClock_two_zero_explicit (t : ℝ) :
    bandClock 2 0 t =
      1 - (4/3:ℝ)*Real.exp (-2*t) + (1/3:ℝ)*Real.exp (-8*t) := by
  unfold bandClock fisherClock thermalFactor
  have hr : relaxationRate 2 = 8 := by norm_num [relaxationRate, order]
  have ho : order 2 = 1 := by norm_num [order]
  rw [hr, ho]
  ring_nf

theorem bandClock_two_zero_strong (t : ℝ) (ht : 0 < t) :
    2*Real.exp (-2*t)*scale t^2 ≤ bandClock 2 0 t := by
  let q : ℝ := Real.exp (-2*t)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := by
    dsimp [q]
    rw [Real.exp_le_one_iff]
    linarith
  have hdiff :
      (1-(4/3:ℝ)*q+(1/3:ℝ)*q^4) - 2*q*(1-q)^2 =
        (1-q)^3*(3-q)/3 := by ring
  have hq4 : Real.exp (-8*t) = q^4 := by
    dsimp [q]
    calc
      Real.exp (-8*t) = Real.exp (((-2*t)+(-2*t))+((-2*t)+(-2*t))) := by
        congr 1
        ring
      _ = Real.exp (-2*t)^4 := (exp_pow_four (-2*t)).symm
  have hnon : 0 ≤ (1-q)^3*(3-q)/3 := by
    apply div_nonneg
    · exact mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1-q) _) (by linarith)
    · norm_num
  rw [bandClock_two_zero_explicit, hq4]
  unfold scale
  rw [show Real.exp (-2*t) = q by rfl]
  nlinarith [hdiff, hnon]

theorem centered_dilation_increment (η : Measure (Space 2)) (hs : Standard η)
    (j : Fin 2) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (v : Space 2) (h : ℝ) :
    h * deriv (Shift.dilation η j t v) 1 -
        h^2 * (r2 (Shift.off j v) / (4*scale t)) ≤
      Shift.dilation η j t v (1+h) - Shift.dilation η j t v 1 := by
  obtain ⟨E, _, _, _⟩ := universal_realization (d := 2) (by omega)
  let z : Space 2 := Shift.off j v
  let x : Space 2 := v j • e j
  let c : ℝ := Real.exp (-2*t)
  let β : ℝ := bandClock 2 0 t
  let ρ : ℝ → Measure (Space 2) :=
    fun q => tagResidualCurve η 0 (x + q • z) t
  let J : ℝ → Space 2 ≃ᵐ Space 2 :=
    fun q => (Homeomorph.addRight (-(((q-1)*c) • z))).toMeasurableEquiv
  let R : ℝ → Measure (Space 2) := fun q => Measure.map (J q) (ρ q)
  let X : ℝ → Records 2 → Space 2 := fun q => Shift.clockRay E η t x z q
  let Y : ℝ → Records 2 → Space 2 := fun q p => J q (X q p)
  let W : Records 2 → Space 2 := fun p => Shift.clockRayVelocity E η t z p - c • z
  have hβ : 0 < β := by
    dsimp [β]
    exact bandClock_pos_of_pos (d := 2) (by omega) (by norm_num) (by norm_num) ht
  have hlin (q : ℝ) : LinearLaw (tagResidual η 0)
      (tagResidualCurve η 0 (x + q • z)) := by
    exact tagResidualSystem_linear_solution hs (by omega) (by norm_num)
      (fun i => hs.diffusivity_nonneg (by omega) i) (x + q • z)
  have hprobOrig (q : ℝ) : IsProbabilityMeasure (ρ q) := by
    dsimp [ρ]
    exact (hlin q).prob t ht.le
  have hmomOrig (q : ℝ) : SecondMoments (ρ q) := by
    dsimp [ρ]
    exact (hlin q).second t ht.le
  have hJiso (q : ℝ) (a b : Space 2) : r2 (J q a - J q b) = r2 (a-b) := by
    simp [J, Homeomorph.addRight, r2]
  have hJvol (q : ℝ) : MeasurePreserving (J q) volume volume := by
    simpa [J, Homeomorph.addRight, sub_eq_add_neg] using
      (measurePreserving_sub_right volume (((q-1)*c) • z))
  have htrans (q : ℝ) : MeasurePreserving (J q) (ρ q) (R q) := by
    exact ⟨(J q).measurable, rfl⟩
  have hshift (q : ℝ) : MeasurePreserving
      (fun y : Space 2 => y - (((q-1)*c) • z)) (ρ q) (R q) := by
    refine ⟨by fun_prop, ?_⟩
    rw [show (fun y : Space 2 => y - (((q-1)*c) • z)) = J q by
      funext y
      simp [J, Homeomorph.addRight, sub_eq_add_neg], (htrans q).map_eq]
  have hprob (q : ℝ) : IsProbabilityMeasure (R q) := by
    letI : IsProbabilityMeasure (ρ q) := hprobOrig q
    constructor
    change Measure.map (J q) (ρ q) Set.univ = 1
    rw [Measure.map_apply (J q).measurable MeasurableSet.univ, preimage_univ]
    exact measure_univ
  have hmom (q : ℝ) : SecondMoments (R q) := by
    letI : IsProbabilityMeasure (ρ q) := hprobOrig q
    simpa [R] using Shift.secondMoments_map_iso (hmomOrig q) (hJiso q)
  have hH (q : ℝ) :
      Moving.H (law (logMix (ρ q) 1 β)) = Moving.H (law (logMix (R q) 1 β)) := by
    letI : IsProbabilityMeasure (ρ q) := hprobOrig q
    letI : IsProbabilityMeasure (R q) := hprob q
    exact Shift.smooth_sub hβ (hmomOrig q) (hmom q) (((q-1)*c) • z) (hshift q)
  have hpresOrig (q : ℝ) :
      MeasurePreserving (X q) E.P (law (logMix (ρ q) 1 β)) := by
    simpa [X, ρ, β, x, z] using
      Shift.clockRay_preserving E (by omega) hs ht x z q
  have hpres (q : ℝ) :
      MeasurePreserving (Y q) E.P (law (logMix (R q) 1 β)) := by
    letI : IsProbabilityMeasure (ρ q) := hprobOrig q
    letI : IsProbabilityMeasure (R q) := hprob q
    have hlog := Shift.logMix_map (s := β) hβ (htrans q) (hJvol q) (hJiso q)
    refine ⟨(J q).measurable.comp (hpresOrig q).measurable, ?_⟩
    change Measure.map (J q ∘ X q) E.P = law (logMix (R q) 1 β)
    rw [← Measure.map_map (J q).measurable (hpresOrig q).measurable,
      (hpresOrig q).map_eq]
    exact hlog
  have hpath (a b : ℝ) (p : Records 2) : Y b p - Y a p = (b-a) • W p := by
    have hb : Y b p = X b p - ((b-1)*c) • z := by
      simp [Y, J, Homeomorph.addRight, sub_eq_add_neg]
    have ha : Y a p = X a p - ((a-1)*c) • z := by
      simp [Y, J, Homeomorph.addRight, sub_eq_add_neg]
    rw [hb, ha]
    have hclock : X b p - X a p =
        (b-a) • Shift.clockRayVelocity E η t z p := by
      simpa [X] using Shift.clockRay_path E η t x z a b p
    ext i
    have hc := congrFun hclock i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hc
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    dsimp [W]
    nlinarith [hc]
  have hYone : Y 1 = X 1 := by
    funext p
    simp [Y, J, Homeomorph.addRight, sub_eq_add_neg]
  have hHorig (q : ℝ) :
      Moving.H (law (logMix (ρ q) 1 β)) = Shift.dilation η j t v q := by
    have hm : MinDiffusion η 0 :=
      ⟨le_rfl, zero_le_one, hs.diffusivity_nonneg (by omega)⟩
    rw [← CommonLinear.heat (by omega) hs hm (x + q • z) zero_lt_one ht]
    simp [Moving.H, entropyAt, Shift.dilation, x, z, Shift.off]
  let u : Space 2 → ℝ := logMix (ρ 1) 1 β
  haveI : IsProbabilityMeasure (ρ 1) := hprobOrig 1
  have hprep : Prepared u := (hmomOrig 1).prepared_mix_general 1 hβ
  have hpresXone : MeasurePreserving (X 1) E.P (law u) := by
    simpa [u] using hpresOrig 1
  have hscoreMem (i : Fin 2) : MemLp (fun p : Records 2 => D i u (X 1 p)) 2 E.P :=
    (hprep.score i).comp_measurePreserving hpresXone
  have hscoreZero (i : Fin 2) :
      (∫ p, D i u (X 1 p) ∂E.P) = 0 := by
    have hh := (tagFields_of_prepared hprep).zero hpresXone i
    have hv := hh.value
    change (∫ p, -D i u (X 1 p) ∂E.P) = 0 at hv
    rw [integral_neg] at hv
    linarith
  have hresMem (i : Fin 2) :
      MemLp (fun p : Records 2 => Shift.sectionResidual E η t i p z) 2 E.P := by
    change MemLp ((fun p : Records 2 =>
      (clockPosition E η t (p,z) - clockPosition E η t (p,0)) i) -
        fun _ : Records 2 => Real.exp (-2*t) * z i) 2 E.P
    exact (Shift.fixed_side_response_mem E (by omega) hs z t ht i).sub
      (memLp_const _)
  have hderiv :
      deriv (Shift.dilation η j t v) 1 =
        workPair E.P u (X 1) (Shift.clockRayVelocity E η t z) := by
    have hh := Shift.dilation_score E (by omega) hs ht ht' v j 1 (by norm_num)
    have hsplit : x + z = v := by
      dsimp [x, z]
      simp [Shift.off]
    simpa [Shift.dilation, X, u, ρ, β, x, z, hsplit] using hh
  have hworkV :
      workPair E.P u (X 1) (Shift.clockRayVelocity E η t z) =
        ∑ i : Fin 2, ∫ p, D i u (X 1 p) * Shift.sectionResidual E η t i p z ∂E.P := by
    unfold workPair
    apply Finset.sum_congr rfl
    intro i hi
    have hv (p : Records 2) :
        (Shift.clockRayVelocity E η t z p) i =
          Shift.sectionResidual E η t i p z + Real.exp (-2*t) * z i := by
      simp [Shift.clockRayVelocity, Shift.sectionResidual]
    have hp : Integrable (fun p : Records 2 => D i u (X 1 p) *
        Shift.sectionResidual E η t i p z) E.P :=
      (hscoreMem i).integrable_mul (hresMem i)
    have hconst : MemLp (fun _ : Records 2 => Real.exp (-2*t) * z i) 2 E.P :=
      memLp_const _
    have hc : Integrable (fun p : Records 2 => D i u (X 1 p) *
        (Real.exp (-2*t) * z i)) E.P :=
      (hscoreMem i).integrable_mul hconst
    calc
      (∫ p, D i u (X 1 p) * (Shift.clockRayVelocity E η t z p) i ∂E.P) =
          ∫ p, D i u (X 1 p) * Shift.sectionResidual E η t i p z +
            D i u (X 1 p) * (Real.exp (-2*t) * z i) ∂E.P := by
        apply integral_congr_ae
        filter_upwards with p
        rw [hv p]
        ring
      _ = (∫ p, D i u (X 1 p) * Shift.sectionResidual E η t i p z ∂E.P) +
          (∫ p, D i u (X 1 p) * (Real.exp (-2*t) * z i) ∂E.P) := integral_add hp hc
      _ = ∫ p, D i u (X 1 p) * Shift.sectionResidual E η t i p z ∂E.P := by
        simp [integral_mul_const, hscoreZero i]
  have hworkW : workPair E.P u (Y 1) W =
      ∑ i : Fin 2, ∫ p, D i u (X 1 p) * Shift.sectionResidual E η t i p z ∂E.P := by
    rw [hYone]
    unfold workPair
    apply Finset.sum_congr rfl
    intro i hi
    apply integral_congr_ae
    filter_upwards with p
    simp [W, c, Shift.clockRayVelocity, Shift.sectionResidual]
  have hwork : workPair E.P u (Y 1) W = deriv (Shift.dilation η j t v) 1 := by
    rw [hworkW, ← hworkV, hderiv]
  have hspeed : speedSq E.P W = Real.exp (-2*t) * scale t * r2 z := by
    unfold speedSq
    calc
      (∑ i : Fin 2, ∫ p, (W p i)^2 ∂E.P) =
          ∑ i : Fin 2, ∫ p, (Shift.sectionResidual E η t i p z)^2 ∂E.P := by
        apply Finset.sum_congr rfl
        intro i hi
        apply integral_congr_ae
        filter_upwards with p
        simp [W, c, Shift.clockRayVelocity, Shift.sectionResidual]
      _ = Real.exp (-2*t) * scale t * r2 z :=
        PlanePoint.section_square_sum E η hs ht z
  have hβstrong : 2*Real.exp (-2*t)*scale t^2 ≤ β := by
    simpa [β] using bandClock_two_zero_strong t ht
  have hscale : 0 < scale t := (scale_range ht).1
  have hcoef :
      (Real.exp (-2*t)*scale t*r2 z)/(2*β) ≤ r2 z/(4*scale t) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right hβstrong (r2_nonneg z)]
  have hcost : h^2 * speedSq E.P W/(2*β) ≤ h^2 * (r2 z/(4*scale t)) := by
    rw [hspeed]
    calc
      (h^2 * (Real.exp (-2*t) * scale t * r2 z))/(2*β) =
          h^2 * ((Real.exp (-2*t) * scale t * r2 z)/(2*β)) := by ring
      _ ≤ h^2 * (r2 z/(4*scale t)) :=
        mul_le_mul_of_nonneg_left hcoef (sq_nonneg h)
  have hdrop := Shift.logMix_path_drop (d := 2) (P := E.P) (R := R)
    (by omega) β 1 (1+h) hβ hprob hmom Y W hpath (hpres 1) (hpres (1+h))
  have hJone : J 1 = (MeasurableEquiv.refl (Space 2)) := by
    ext y
    simp [J, Homeomorph.addRight, sub_eq_add_neg]
  have hJoneFun : ⇑(J 1) = id := by
    funext y
    change (J 1) y = y
    simp [hJone]
  have hRone : R 1 = ρ 1 := by
    change Measure.map (J 1) (ρ 1) = ρ 1
    rw [hJoneFun, Measure.map_id]
  rw [hRone] at hdrop
  rw [(hH (1+h)).symm, hHorig 1, hHorig (1+h), hwork] at hdrop
  have hstep : 1+h-1 = h := by ring
  rw [hstep] at hdrop
  ring_nf at hdrop
  have hdrop' : h * deriv (Shift.dilation η j t v) 1 -
      h^2 * speedSq E.P W * β⁻¹ * (1/2) ≤
        Shift.dilation η j t v (1+h) - Shift.dilation η j t v 1 := by
    nlinarith [hdrop]
  have hcostEq : h^2 * speedSq E.P W/(2*β) =
      h^2 * speedSq E.P W * β⁻¹ * (1/2) := by
    field_simp [ne_of_gt hβ]
  have hfinal : h * deriv (Shift.dilation η j t v) 1 -
      h^2 * (r2 z/(4*scale t)) ≤
        h * deriv (Shift.dilation η j t v) 1 - h^2 * speedSq E.P W * β⁻¹ * (1/2) := by
    rw [← hcostEq]
    linarith [hcost]
  exact hfinal.trans hdrop'

theorem explicit_steps : PlaneTilt.Steps (1/10:ℝ) := by
  intro ε j t δ v ha η hs hj h hh
  have hdirect := centered_dilation_increment η hs j ha.time ha.upper v h
  rw [PlaneTilt.point_identity hs hj v t] at hdirect
  have hsector := sector_of_window (y := δ/scale t) ha.time
    (by rw [mul_div_cancel₀ _ (scale_range ha.time).1.ne']; exact ha.region)
  have hmin := (min_cost hsector j v).trans_lt ha.gain
  have hspos : 0 < scale t := (scale_range ha.time).1
  have hz : 0 < r2 (Shift.off j v) :=
    lt_of_lt_of_le (by positivity) ha.side.1.le
  have hcoef : (1/6:ℝ) + h/4 ≤ 5/26 := by
    nlinarith [hh.2]
  have hcharge :
      PlaneTilt.price j t v + h*(r2 (Shift.off j v)/(4*scale t)) ≤
        5/26*(r2 (Shift.off j v)/scale t) +
          9/200*scale t*(2+r2 v) := by
    unfold PlaneTilt.price
    have hnon : 0 ≤ r2 (Shift.off j v)/scale t := div_nonneg (r2_nonneg _) hspos.le
    have heq : h*(r2 (Shift.off j v)/(4*scale t)) =
        (h/4)*(r2 (Shift.off j v)/scale t) := by
      field_simp [hspos.ne']
    nlinarith [mul_le_mul_of_nonneg_right hcoef hnon, heq]
  have hbase : PlaneTilt.price j t v + h*(r2 (Shift.off j v)/(4*scale t)) <
      deriv (pointEntropy j δ t v) 1 := lt_of_le_of_lt hcharge hmin
  have hhpos : 0 < h := hh.1
  have hstrict := mul_lt_mul_of_pos_left hbase hhpos
  have hdirect' : h * deriv (pointEntropy j δ t v) 1 -
      h^2*(r2 (Shift.off j v)/(4*scale t)) ≤ PlaneTilt.gain j t δ h v := by
    simpa [PlaneTilt.gain] using hdirect
  linarith

end PlaneTilt

end
end Landau.Sharp
