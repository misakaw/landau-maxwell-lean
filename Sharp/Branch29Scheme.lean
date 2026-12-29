module
public import Sharp.Branch29Budget
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Branch
variable {d : ℕ}

open scoped BigOperators
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout Grid)
open Stage Roll
variable {T r c h : ℝ} {x z : Space d} {k : Fin d} {i n : ℕ}
  {M : ℝ → Space d} {f : Space d → ℝ}

theorem cubic (r C ε : ℝ) (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ h, 0 ≤ h → h < δ →
      h ≤ 1 ∧ C*radius r h^3 ≤ ε*h := by
  have hc : ContinuousAt (fun y => C*r^3*Real.sqrt y) 0 := by fun_prop
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hc ε he
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro h h0 ht
  obtain ⟨hle,h1⟩ := lt_min_iff.mp ht
  have hv := hh (x:=h) (by rwa [Real.dist_eq,sub_zero,abs_of_nonneg h0])
  simp only [Real.dist_eq,Real.sqrt_zero,mul_zero,sub_zero] at hv
  refine ⟨h1.le,?_⟩
  rw [radius_cube _ h0,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hv.le) h0

variable (m : ℕ → Mesh d T) (k : Fin d) (x : Space d)

theorem start :
    March.Start (Measure.dirac x) (fun j => (m j).U k x) (fun j => (m j).V k x) := by
  constructor
  filter_upwards with j
  intro n f hf
  simpa only [integral_dirac] using (m j).initial k x hf

theorem scheme (hd : 2 ≤ d) (hr : Limits k x r) (hs : ∀ᶠ j in atTop, (m j).Suitable r M)
    (hmesh : March.Fine (fun j => (m j).grid)) :
    March.Scheme (fun j => (m j).grid) M k (Hot.arm k x)
      (fun j => (m j).U k x) (fun j => (m j).V k x) := by
  constructor
  · intro n f hf ε he
    obtain ⟨c,hc⟩ := Seed.control (r+1) hf
    obtain ⟨δ,hδ,h⟩ := cubic r (11*c) ε he
    filter_upwards [hs,hmesh _ hδ] with j hj hj'
    intro i hi
    obtain ⟨h₁,h₂⟩ := h _ ((m j).grid.nonneg hi) (hj' i hi)
    exact ((m j).ordinary_error k x hd hr hj hi h₁ hc).trans h₂
  intro n f hf ε he
  obtain ⟨c,hc⟩ := Seed.control (r+1) hf
  obtain ⟨δ,hδ,h⟩ := cubic r ((11*Mesh.momentCap T k x+4)*c) ε he
  filter_upwards [hs,hmesh _ hδ] with j hj hj'
  intro i hi
  obtain ⟨h₁,h₂⟩ := h _ ((m j).grid.nonneg hi) (hj' i hi)
  exact ((m j).signed_error k x hd hr hj hi h₁ hc).trans h₂

#print axioms scheme
#print axioms start

end Branch
end
end Landau.Sharp
