module

public import Landau.AffineFrame

@[expose] public section

/-! Jointly measurable realization with an independent initial point.
The coordinate representing any fixed point agrees almost surely with
the affine interpolation, at each fixed time. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


abbrev World (d : ℕ) := Records d × Space d
abbrev Frame (d : ℕ) := Space d × (Fin d → Space d)

def evalFrame (A : Frame d) (z : Space d) :=
  A.1 + ∑ i, z i • (A.2 i - A.1)

theorem evalFrame_cont : Continuous (Function.uncurry (evalFrame (d := d))) := by
  unfold Function.uncurry evalFrame
  fun_prop

variable {S : System d}

namespace System.Affine

def atStart (ha : S.Affine) (z : Space d) : Model d := ⟨S,ha.controlled,z⟩

def readFrame (ha : S.Affine) (t : ℝ) (r : Records d) : Frame d :=
  ((ha.atStart 0).value t r,fun i => (ha.atStart (e i)).value t r)

theorem frame_cylinder (ha : S.Affine) (t : ℝ) : Cylinder (ha.readFrame t) :=
  ((ha.atStart 0).cylinder t).pair (Cylinder.family fun i => (ha.atStart (e i)).cylinder t)

theorem frame_eval (ha : S.Affine) (t : ℝ) (r : Records d) (z : Space d) :
    evalFrame (ha.readFrame t r) z = interpolate (fun x => (ha.atStart x).value t r) z := rfl

theorem frame_sample (ha : S.Affine) (t : ℝ) (n : ℕ) (w : Seed d) (z : Space d) :
    evalFrame (ha.readFrame t (record n w)) z =
      S.sample (mesh 1 n) z (tick n t) w := by
  rw [ha.frame_eval]
  simp only [Model.read,Model.approx,atStart]
  exact (ha.sample (mesh 1 n) (tick n t) w).interpolate_eq z

end System.Affine

namespace Experiment
variable [NeZero d] (E : Experiment d)

def flow (ha : S.Affine) (t : ℝ) (p : World d) : Space d :=
  evalFrame (ha.readFrame t (E.obs p.1)) p.2

def drivers (a : Axis d) (t : ℝ) (p : World d) := E.brown a t p.1

theorem flow_eval (ha : S.Affine) (t : ℝ) (w : Records d) (z : Space d) :
    E.flow ha t (w,z) = interpolate (fun x => E.path (ha.atStart x) t w) z := rfl

theorem flow_meas (ha : S.Affine) (t : ℝ) : Measurable (E.flow ha t) :=
  evalFrame_cont.measurable.comp
    ((((ha.frame_cylinder t).measurable.comp E.meas).comp measurable_fst).prodMk measurable_snd)

theorem flow_paths (hc : E.ContinuousPaths) (ha : S.Affine) (p : World d) :
    ContinuousOn (fun t => E.flow ha t p) (Ici 0) := by
  rcases p with ⟨w,z⟩
  simp only [E.flow_eval,interpolate]
  refine (hc (ha.atStart 0) w).add (continuousOn_finsetSum _ fun i _ => ?_)
  exact (continuousOn_const (c := z i)).smul ((hc (ha.atStart (e i)) w).sub (hc (ha.atStart 0) w))

theorem flow_affine (ha : S.Affine) (t : ℝ) (w : Records d) :
    Aff (fun z => E.flow ha t (w,z)) :=
  interpolate_aff (fun x => E.path (ha.atStart x) t w)

theorem flow_section (ha : S.Affine) (t : ℝ) (z : Space d) :
    (fun w => E.flow ha t (w,z)) =ᵐ[E.P] E.path (ha.atStart z) t := by
  have hf : Cylinder (fun r => evalFrame (ha.readFrame t r) z) :=
    ((ha.frame_cylinder t).pair (Cylinder.const z)).comp evalFrame_cont
  have hh := (hf.sub ((ha.atStart z).cylinder t)).comp (T := r2) smooth_r2.continuous
  have hb := E.bound_const (C := 0) hh (fun _ => r2_nonneg _) (by
    refine Eventually.of_forall fun n => ?_
    simp only [ha.frame_sample,Model.read,Model.approx,System.Affine.atStart,sub_self]
    simp [r2])
  exact ae_eq_of_r2 hb.1 hb.2

theorem flow_zero (ha : S.Affine) (μ : Measure (Space d)) [IsProbabilityMeasure μ] :
    E.flow ha 0 =ᵐ[E.P.prod μ] Prod.snd := by
  have h : ∀ᵐ w ∂E.P, ∀ z, E.flow ha 0 (w,z) = z := by
    have hi : ∀ᵐ w ∂E.P, ∀ i : Fin d, E.path (ha.atStart (e i)) 0 w = e i :=
      ae_all_iff.mpr fun i => E.initial (ha.atStart (e i))
    filter_upwards [hi,E.initial (ha.atStart 0)] with w hw h₀ z
    change E.path (ha.atStart 0) 0 w = 0 at h₀
    rw [E.flow_eval]
    simp only [interpolate,hw,h₀]
    exact (Aff.identity (d := d)).interpolate_eq z
  have he := (measurePreserving_fst (μ := E.P) (ν := μ)).quasiMeasurePreserving.ae h
  exact he.mono fun p hp => hp p.2

end Experiment

end
end Landau.Velocity.Walk
