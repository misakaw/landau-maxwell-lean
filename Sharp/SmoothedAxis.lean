module
public import Sharp.AxisRate
public import Sharp.RotationDefect
public import Sharp.AxisPass
public import Sharp.AxisFlow

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem smoothed_axis {d : ℕ} {ν : Curve d} {t δ : ℝ}
    (hv : MomentFlow ν) (ht : 0 ≤ t) (n : ℕ)
    (hδ : ∀ i, sourceTemperature ν n i ≤ (d:ℝ)-δ*order d) :
    let I := fun i τ => info (flowLog ν (regR n) (regS n) τ) i
    ∀ᵐ x : ℝ, x ∈ Icc 0 t → ∀ i, deriv (I i) x / 2 ≤
      I i x + (∑ j, I j x-(d:ℝ)*I i x)/order d -
        lowerCoeff d δ x*(I i x)^2 := by
  let I := fun i τ => info (flowLog ν (regR n) (regS n) τ) i
  let M := flowCoeff ν (regR n) (regS n)
  let U := flowLog ν (regR n) (regS n)
  have hd := hv.dim
  have hrs : Rescaling (regR n) (regS n) := rescaling_reg n
  have hf := hv.smoothed (b := t) hrs le_rfl
  have hb : ∀ᵐ x, ∀ i, x ∈ Icc 0 t → deriv (I i) x = axisIntegral M U i x :=
    ae_all_iff.2 fun i => (hv.coordinate_ac i hrs le_rfl ht).2
  have hr := (ae_restrict_iff' measurableSet_Icc).mp (hf.regular_ae ht)
  filter_upwards [hb,hr] with x hx hreg hw
  have := hf.probability x hw
  have ha := (hv.allowed hrs x hw.1).nonneg
  have hg := hreg hw
  have hqpos : 0 < order d := order_pos hd
  have hMformula (i : Fin d) :
      M x i = 1+thermalFactor d x*(1-sourceTemperature ν n i)/order d := by
    change (regR n)^2 * diffusivity (ν x) i + regS n = _
    rw [hv.prescribed_eq hw.1]
    unfold prescribed diffusivity sourceTemperature thermalFactor
    have hdq : (d:ℝ) = order d + 1 := by simp [order]
    rw [hdq]
    field_simp [hqpos.ne']
    linear_combination (order d + Real.exp (-(relaxationRate d * x))) *
      (hrs.2.2)
  have hMlower (i : Fin d) : lowerCoeff d δ x ≤ M x i := by
    rw [hMformula i]
    unfold lowerCoeff
    have htemp : δ ≤ ((d:ℝ)-sourceTemperature ν n i)/order d := by
      rw [le_div_iff₀ hqpos]
      linarith [hδ i]
    have hgap : 0 ≤ (d:ℝ)-sourceTemperature ν n i-δ*order d := by
      linarith [hδ i]
    have hterm : 0 ≤ thermalFactor d x *
        ((d:ℝ)-sourceTemperature ν n i-δ*order d) :=
      mul_nonneg (thermalFactor_pos d x).le hgap
    have hdq : (d:ℝ) = order d + 1 := by simp [order]
    have hnum : (1-(1-δ)*thermalFactor d x)*order d ≤
        order d+thermalFactor d x*(1-sourceTemperature ν n i) := by
      have hdiff : 0 ≤ order d+thermalFactor d x*(1-sourceTemperature ν n i)-
          (1-(1-δ)*thermalFactor d x)*order d := by
        have heq : order d+thermalFactor d x*(1-sourceTemperature ν n i)-
            (1-(1-δ)*thermalFactor d x)*order d =
            thermalFactor d x*((d:ℝ)-sourceTemperature ν n i-δ*order d) := by
          rw [hdq]
          ring
        rw [heq]
        exact hterm
      linarith
    calc
      1-(1-δ)*thermalFactor d x =
          ((1-(1-δ)*thermalFactor d x)*order d)/order d := by
            field_simp [hqpos.ne']
      _ ≤ (order d+thermalFactor d x*(1-sourceTemperature ν n i))/order d :=
        (div_le_div_of_nonneg_right hnum hqpos.le)
      _ = 1+thermalFactor d x*(1-sourceTemperature ν n i)/order d := by
        field_simp [hqpos.ne']
  intro i
  have hb' := axis_rate_of_rotation i hd hg (M x) ha
    (hg.coordinate_rotation_defect_mean i)
  rw [hx i hw]
  refine hb'.trans ?_
  have hsquare : 0 ≤ (info (U x) i)^2 := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_right (hMlower i) hsquare
  linarith

end
end Landau.Sharp
