module
public import Sharp.AxisRate
public import Sharp.RotationDefect
public import Sharp.AxisPass
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ : ℝ}


def lowerCoeff (d : ℕ) (δ t : ℝ) := 1-(1-δ)*thermalFactor d t

theorem lowerCoeff_nonneg (hd : 2 ≤ d) (hδ : 0 ≤ δ) (ht : 0 ≤ t) :
    0 ≤ lowerCoeff d δ t := by
  unfold lowerCoeff
  linarith only [thermalFactor_le hd ht,mul_nonneg hδ (thermalFactor_pos d t).le]

theorem coordinate_ode (hv : MomentFlow ν) (ht : 0 ≤ t)
    (hδ : MinDiffusion (ν 0) δ) {r s : ℝ} (hrs : Rescaling r s) :
    let I := fun i τ => info (flowLog ν r s τ) i
    ∀ᵐ x : ℝ, x ∈ Icc 0 t → ∀ i, deriv (I i) x / 2 ≤
      I i x + (∑ j, I j x-(d:ℝ)*I i x)/order d - lowerCoeff d δ x*(I i x)^2 := by
  let I := fun i τ => info (flowLog ν r s τ) i
  let M := flowCoeff ν r s
  let U := flowLog ν r s
  have hd := hv.dim
  have hf := hv.smoothed (b := t) hrs le_rfl
  have hb : ∀ᵐ x, ∀ i, x ∈ Icc 0 t → deriv (I i) x = axisIntegral M U i x :=
    ae_all_iff.2 fun i => (hv.coordinate_ac i hrs le_rfl ht).2
  have hr := (ae_restrict_iff' measurableSet_Icc).mp (hf.regular_ae ht)
  filter_upwards [hb,hr] with x hx hreg hw
  have := hf.probability x hw
  have ha := (hv.allowed hrs x hw.1).nonneg
  have hg := hreg hw
  have hl : ∀ i, 1-(1-δ) ≤ diffusivity (ν 0) i := by simpa using hδ.2.2
  have hu := opposite_edge _ ((hv.normal 0 le_rfl).sum_diffusivity hd) hl
  have he := coeff_band hv hw.1 (sub_nonneg.mpr hδ.2.1)
    (mul_nonneg (order_pos hd).le (sub_nonneg.mpr hδ.2.1)) hl hu hrs
  intro i
  rw [hx i hw]
  have hb' := axis_rate_of_rotation i hd hg (M x) ha
    (hg.coordinate_rotation_defect_mean i)
  refine hb'.trans (sub_le_sub_left ?_ _)
  exact mul_le_mul_of_nonneg_right (he i).1 (sq_nonneg _)

#print axioms coordinate_ode

end
end Landau.Sharp
