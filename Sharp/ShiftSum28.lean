module
public import Sharp.ShiftLocal28
public import Sharp.ShiftTransfer28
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

def total (ρ : Measure Ω) (q : ℝ) (Y V : Ω → Space d) (z : ℝ) : Jet where
  val := ∑ i, (integrated ρ q Y V i z).val
  first := ∑ i, (integrated ρ q Y V i z).first
  second := ∑ i, (integrated ρ q Y V i z).second

def quota (d : ℕ) (m : ℝ) := (d:ℝ) * (1536 * ((39304*(2:ℝ)^d)*(1+m)))

theorem Model.total_regular (h : Model ρ q Y V) :
    Jet.Regular (total ρ q Y V) := by
  intro z
  exact ⟨HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (h.integrated_regular i z).1,
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (h.integrated_regular i z).2⟩

theorem sum_le_cap {f : Fin d → ℝ} {c : ℝ} (h : ∀ i, |f i| ≤ c) :
    |∑ i, f i| ≤ (d:ℝ)*c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem Model.total_under (h : Model ρ q Y V) (z : ℝ) :
    Jet.Under (total ρ q Y V z) (quota d (moment6 ρ V)) :=
  ⟨sum_le_cap fun i => (h.integrated_under i z).val,
    sum_le_cap fun i => (h.integrated_under i z).first,
    sum_le_cap fun i => (h.integrated_under i z).second⟩

theorem Model.control (h : Model ρ q Y V) {H : ℝ → ℝ} {B : ℝ}
    (hB : quota d (moment6 ρ V) ≤ B)
    (hH : ∀ z, HasDerivAt H (total ρ q Y V z).val z)
    (h0 : (total ρ q Y V 0).val = 0) :
    Control H (fun z => (total ρ q Y V z).val) (fun z => (total ρ q Y V z).first) B := by
  refine ⟨hH,fun z => (h.total_regular z).1,h0,
    fun z _ => (h.total_under z).val.trans hB,fun z _ => (h.total_under z).first.trans hB,?_⟩
  intro z hz
  rcases hz.eq_or_lt with hz|hz
  · simp [← hz]
  obtain ⟨w,_,he⟩ := secant (fun u => (h.total_regular u).2) hz
  rw [sub_zero] at he
  rw [← he,abs_mul,abs_of_pos hz]
  exact mul_le_mul_of_nonneg_right ((h.total_under w).second.trans hB) hz.le

#print axioms Model.control

end Shift

end
end Landau.Sharp
