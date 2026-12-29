module
public import Sharp.Peak29FixedOriginal
public import Sharp.SplitHeat29TangentExact
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Peak

open Landau.Velocity.Atom

variable {m d : ℕ}

namespace Fixed
open Landau.Dynamics
variable {t a b c r δ : ℝ} {ν : Curve d} {x : Point m d}

open Landau.Paper.TwoBeamAudit Landau.Sharp.Dual.SplitHeat

/-- Both widths are independent of the solution. In the neighborhood
of lines the lower endpoint of the time interval is exactly zero. -/
theorem close (hd : 4 ≤ d) :
    ∃ b > (0:ℝ), ∀ ξ : Curve d, Weak ξ → Normalized (ξ 0) →
      ∀ w : Space d, r2 w = 1 → Thin.transverse (ξ 0) w ≤ b →
        ∀ t ∈ Ioc (0:ℝ) (1/5), ScaledD ξ t + scale t/50 ≤ (d:ℝ)+1 := by
  have hd' : 2 ≤ d := by omega
  obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (Tangent.fixed (d:=d) (by omega))
  obtain ⟨b,hb,hh⟩ := shift_band hd ha
  refine ⟨b,hb,?_⟩
  intro ξ hv hn w hw he t ht
  rcases le_total t a with h₁|h₁
  · have hh' : scaledSupremum d t + t/4 ≤ (d:ℝ)+1 := h ⟨ht.1,h₁⟩
    rw [← le_sub_iff_add_le,fixed_bound_iff hd' ht.1] at hh'
    have hs : scale t ≤ 2*t := by unfold scale;linarith only [Real.add_one_le_exp (-2*t)]
    linarith only [hh' ξ hv hn,hs,ht.1]
  exact hh t ⟨h₁,ht.2⟩ ξ hv hn w hw he

def Applies (d : ℕ) (b : ℝ) : Prop :=
  ∀ f : ℝ → Space d → ℝ, testData f → ∀ w : Space d, r2 w = 1 →
    Thin.transverse (densityMeasure (f 0)) w ≤ b →
      ∀ t ∈ Ioc (0:ℝ) (1/5), Thin.actual f t+scale t/50 ≤ (d:ℝ)+1

theorem physical_close (hd : 4 ≤ d) : ∃ b > (0:ℝ), Applies d b := by
  obtain ⟨b,hb,hh⟩ := close hd
  refine ⟨b,hb,?_⟩
  intro f hf w hw he t ht
  obtain ⟨ξ,hv,hn,h₀,hx⟩ := physical (by omega) hf ht.1
  rw [← hx]
  exact hh ξ hv hn w hw (h₀ ▸ he) t ht

theorem optimal (hd : 4 ≤ d) :
    ∃ b > (0:ℝ), ∀ r ∈ Ioc 0 b, ∀ a ∈ Ioc (0:ℝ) (1/5),
      IsLeast {C | Tube d a r C} ((d:ℝ)+1) := by
  obtain ⟨b,hb,h⟩ := physical_close hd
  refine ⟨b,hb,?_⟩
  intro r hr a ha
  refine ⟨?_,fun _ hc => local_lower (by omega) ha.1 hr.1 hc⟩
  intro f hf w hw he t ht
  have hh := h f hf w hw (he.trans hr.2) t ⟨ht.1,ht.2.trans ha.2⟩
  linarith only [hh,Rectangle.positive ht.1]

#print axioms close
#print axioms physical_close
#print axioms optimal

end Fixed
end Peak
end
end Landau.Sharp
