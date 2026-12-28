module
public import Sharp.Energy28Labels
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

def AxialData (μ : Measure (Space d)) (k : Fin d) := Velocity.diagonal μ k = (d:ℝ)

variable {k : Fin d}

theorem AxialData.cold (h : AxialData μ k) (hs : Standard μ) (hi : i ≠ k) :
    Velocity.diagonal μ i = 0 := by
  have hu : (∑ j ∈ Finset.univ.erase k, Velocity.diagonal μ j) = 0 := by
    have hv := Finset.add_sum_erase Finset.univ (Velocity.diagonal μ) (Finset.mem_univ k)
    rw [hs.trace,show Velocity.diagonal μ k = (d:ℝ) from h] at hv
    exact add_left_cancel (hv.trans (add_zero _).symm)
  have hi' := Finset.single_le_sum (f:=Velocity.diagonal μ)
    (fun j _ => hs.diag_nonneg j) (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)
  exact le_antisymm (hi'.trans hu.le) (hs.diag_nonneg i)

theorem AxialData.start {ι : Type*} [Fintype ι] {A : Cloud ι d}
    (h : AxialData A.start k) (hs : Standard A.start) (a : ι) :
    A.z a = A.z a k • e k := by
  funext i
  by_cases hi : i=k
  · subst i; simp [e]
  simp [e,Ne.symm hi,A.coord_vanish _ (h.cold hs hi) a]

theorem AxialData.matrix (h : AxialData μ k) (hd : 2 ≤ d) (hs : Standard μ) (t : ℝ)
    (i : Fin d) : prescribed μ t i =
      if i=k then 1-thermalFactor d t else 1+thermalFactor d t/order d := by
  have hq := order_pos hd
  unfold prescribed diffusivity
  split
  · next hi =>
    subst i
    rw [show Velocity.diagonal μ k = (d:ℝ) from h]
    ring
  next hi =>
    rw [h.cold hs hi]
    field_simp
    unfold order
    ring

theorem AxialData.temp (h : AxialData μ k) (hs : Standard μ) (t : ℝ)
    (i : Fin d) : clockTemp μ t i =
      if i=k then 1 + order d * thermalFactor d t else 1-thermalFactor d t := by
  unfold clockTemp
  split
  · next hi =>
    subst i
    rw [show Velocity.diagonal μ k = (d:ℝ) from h]
    unfold order
    ring
  next hi =>
    rw [h.cold hs hi]
    ring

#print axioms AxialData.matrix
#print axioms AxialData.start

end Dual

end
end Landau.Sharp
