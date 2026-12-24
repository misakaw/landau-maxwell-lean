module

public import Landau.MixedTime

@[expose] public section

/-!
# Joint continuity of the four densities used in the time balance
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Angular
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {A : Set ℝ} {U : Path d} {M : ℝ → Fin d → ℝ}

namespace Joint
variable (h : Joint A U) (hm : ∀ i, ContinuousOn (fun t => M t i) A)
include h

theorem correction_cont (i j : Fin d) :
    Joint A (fun t x => correction (U t) x i j) := by
  have hi := h.partialD i
  have hj := h.partialD j
  have hw := h.spin i j
  exact ((((hj.sq.sub hi.sq).sub ((hj.scale 2).mul (hw.partialD i))).sub
    ((hi.scale 2).mul (hw.partialD j))).add ((hw.scale 2).mul (hj.partialD i)))

theorem angular_cont (q : ℝ) : Joint A (fun t => angularSource q (U t)) :=
  (half_sum fun k l => half_sum fun i j => (((h.spin k l).spin i j)).sq).scale _

theorem loss_cont :
    ContinuousOn (lossDensity U) (A ×ˢ univ) := (h.exp.mul (h.angular_cont (order d))).cont

include hm

theorem finite_cont : Joint A (fun t => finiteSource (M t) (order d) (U t)) := by
  have h₁ : Joint A (fun t => firstBlock (M t) (order d) (U t)) :=
    sum_all fun i => ((time (driftRate_cont hm i)).add ((time (hm i)).scale 2)).mul
      (h.partialD i).sq
  have h₂ : Joint A (fun t => cartBlock (M t) (U t)) :=
    sum_all fun i => sum_all fun j =>
      (time ((hm i).mul (hm j))).mul ((h.partialD j).partialD i).sq
  have h₃ : Joint A (fun t => mixedBlock (M t) (U t)) :=
    half_sum fun i j => sum_all fun k =>
      (time (hm k)).mul ((h.spin i j).partialD k).sq
  have h₄ : Joint A (fun t => adjust (M t) (U t)) :=
    half_sum fun i j => (time ((hm i).sub (hm j))).mul (h.correction_cont i j)
  exact ((h₁.sub (h₂.scale 2)).sub (h₃.scale (4/order d))).sub (h₄.scale (2/order d))

theorem gain_cont :
    ContinuousOn (gainDensity M U) (A ×ˢ univ) := (h.exp.mul (h.finite_cont hm)).cont

theorem energy_cont :
    ContinuousOn (energyDensity M U) (A ×ˢ univ) :=
  (h.exp.mul (h.carre_cont h (fieldWeights_cont hm))).cont

theorem time_cont :
    ContinuousOn (timeDensity M U) (A ×ˢ univ) := by
  have hw := fieldWeights_cont hm
  have hr := h.logRate_cont hw
  exact (h.exp.mul (((hr.mul (h.carre_cont h hw)).add (h.carre_cont h (slide_cont hm))).add
    ((h.carre_cont hr hw).scale 2))).cont

end Joint

namespace MomentFlow

variable {ν : Curve d} {r s : ℝ} (h : MomentFlow ν) (hrs : Rescaling r s)
include h hrs

/-- Only the spatial estimates and the two integrability checks remain
at this point. Both are proved below for the actual Gaussian smoothing. -/
theorem to_smoothedFlow {a b : ℝ} (ha : 0 ≤ a)
    (hp : ∀ t ∈ Icc a b, Prepared (flowLog ν r s t))
    (he : Integrable (energyDensity (flowCoeff ν r s) (flowLog ν r s)) (slab a b))
    (hb : Integrable (gainDensity (flowCoeff ν r s) (flowLog ν r s)) (slab a b)) :
    SmoothedFlow (flowCoeff ν r s) (flowLog ν r s) a b := by
  have hs : Icc a b ⊆ Ici 0 := fun _ ht => ha.trans ht.1
  have hw : window (d := d) a b ⊆ Ici (0:ℝ) ×ˢ univ := prod_mono hs Subset.rfl
  have hu := h.joint_log r hrs.2.1
  have hm : ∀ i, ContinuousOn (fun t => flowCoeff ν r s t i) (Ici 0) := h.coeff_continuous
  have ht := h.log_pair hrs
  refine ⟨h.dim,?_,?_,hp,?_,fun i => (hm i).mono hs,
    fun k _ hz => h.coeff_deriv hrs k (ha.trans_lt hz.1),
    fun x t hz => ht.evolution x t (ha.trans_lt hz.1),
    fun c x t hz => ht.X_time x c (ha.trans_lt hz.1),
    (hu.energy_cont hm).mono hw,(hu.time_cont hm).mono hw,
    (hu.gain_cont hm).mono hw,hu.loss_cont.mono hw,he,hb⟩
  · intro t hz
    let _ := (h.normal t (hs hz)).prob
    exact prob_logMix _ _ hrs.2.1
  · exact fun t hz => (h.normal t (hs hz)).mixed_trace r hrs
  · intro t hz
    have hn := h.normal t (hs hz)
    let _ := hn.prob
    exact (hn.mixed_diffusion r h.dim hrs).symm

end MomentFlow
end
end Landau.Velocity
