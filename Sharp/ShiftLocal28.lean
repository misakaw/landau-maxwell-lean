module
public import Sharp.ShiftUniform28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {Y V : Ω → Space d} {q : ℝ}

/-- The majorants depend on the base point of differentiation. Their
size is not used in the estimates of the resulting derivatives. -/
theorem Model.local_env (h : Model ρ q Y V) (t : ℝ) :
    ∃ D : Space d → Ω → ℝ, (∀ x, Integrable (D x) ρ) ∧
      Integrable (fun x => ∫ w, D x w ∂ρ) ∧
      ∀ᵐ w ∂ρ, ∀ z : ℝ, |z-t| ≤ 1 → ∀ x, envelope q Y V z x w ≤ D x w := by
  obtain ⟨b,hb,hb'⟩ := h.bounded
  obtain ⟨C,_,hC⟩ := bounded_shift_kernel_tail (d := d) q b h.pos hb
  have hs : 0 < 4*q^2 := by have := h.pos; positivity
  refine ⟨fun x w => C * gauss (4*q^2) (x-Shift.place q Y V t w),
    fun x => (gauss_center_int ρ (h.place t) hs x).const_mul _,?_,?_⟩
  · simp only [integral_const_mul]
    exact (gauss_center_spatial ρ (h.place t) hs).const_mul _
  filter_upwards [hb'] with w hw
  intro z hz x
  have he := hC (Shift.ray q Y V t x w) (V w) (z-t) hw hz
  rw [ray_scaled h.pos] at he
  rw [envelope,ray_add q Y V t z x w]
  exact he

theorem Model.env_int (h : Model ρ q Y V) (z : ℝ) (x : Space d) :
    Integrable (envelope q Y V z x) ρ := by
  obtain ⟨D,hD,_,hu⟩ := h.local_env z
  have hm := (h.env_meas z).comp (measurable_const (a := x) |>.prodMk
    (measurable_id (α := Ω)))
  refine (hD x).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hu] with w hw
  change ‖envelope q Y V z x w‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (h.env_nonneg _ _ _)]
  exact hw z (by simp) x

theorem Model.local_read (h : Model ρ q Y V) (x : Space d) (k : Signal d) :
    Jet.Local ρ (fun z w => k.read q (Shift.ray q Y V z x w) (V w)) := by
  intro t
  obtain ⟨D,hD,_,hu⟩ := h.local_env t
  refine ⟨_,(hD x).const_mul 4,?_⟩
  filter_upwards [hu] with w hw
  intro z hz
  exact (k.under h.pos _ _).mono (mul_le_mul_of_nonneg_left (hw z hz x) (by norm_num))

theorem Model.component_regular (h : Model ρ q Y V) (i : Fin d) (x : Space d) :
    Jet.Regular (fun z => component ρ q Y V i z x) := by
  have hy := h.center
  exact response_regular h.pos (Y := fun w => q⁻¹ • (x-Y w)) (by fun_prop)
    h.velocity (h.local_read x) i

theorem Model.local_component (h : Model ρ q Y V) (i : Fin d) :
    Jet.Local volume (component ρ q Y V i) := by
  intro t
  obtain ⟨D,hD,hi,hu⟩ := h.local_env t
  refine ⟨_,hi.const_mul 1536,ae_of_all _ fun x z hz => ?_⟩
  have he := h.env_int z x
  refine (h.component_under i z x he).mono (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact integral_mono_ae he (hD x) (hu.mono fun w hw => hw z hz x)

theorem Model.integrated_regular (h : Model ρ q Y V) (i : Fin d) :
    Jet.Regular (integrated ρ q Y V i) :=
  Jet.regular_mean (h.local_component i) (h.component_meas i) (h.component_regular i)

#print axioms Model.integrated_regular

end Shift

end
end Landau.Sharp
