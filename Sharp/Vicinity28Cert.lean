module
public import Sharp.Vicinity28Paid
public import Sharp.Vicinity28Bound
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

namespace Vicinity

open Turn

def ceiling (d : ℕ) (t : ℝ) :=
  2*((order d + 2)*Axial.timeX t*Axial.u (Axial.timeX t)/Axial.s (Axial.timeX t))

def Success (μ : Measure (Space d)) (k : Fin d) (t : ℝ) : Prop :=
  ∃ (p P : Space d) (C : ℝ → ℝ), (∀ i, 0 < p i) ∧ Level k p ∧ 0 ≤ C 0 ∧
    ContinuousOn C (Icc 0 t) ∧
    (∀ s ∈ Ioc 0 t, ∃ r, HasDerivAt C r s ∧ due μ k p t s ≤ r) ∧
    C t ≤ allowance μ t (Axial.timeX t) p P ∧ invoice μ t p P < ceiling d t

variable {k : Fin d}

theorem success_of_gap {ρ : Measure (Space d)} {p P : Space d} {ε : ℝ}
    (hd : 2 ≤ d) (hp : ∀ i, 0 < p i) (hl : Level k p)
    (hc : Charges μ (star k) t P)
    (hD : ∀ s ∈ Ioc 0 t, due ρ k p t s < mainCost μ k p t s + ε)
    (hP : invoice ρ t p (covered ρ μ t ε p P) < ceiling d t) :
    Success ρ k t := by
  obtain ⟨C,h₀,hC,hE,hA⟩ := hc p hp
  refine ⟨p,_,fun s => C s + ε*s,hp,hl,by simpa using h₀,
    hC.add (continuousOn_const.mul continuousOn_id),?_,?_,hP⟩
  · intro s hs
    obtain ⟨r,hr,hh⟩ := hE s hs
    refine ⟨_,hr.add ((hasDerivAt_id' s).const_mul ε),?_⟩
    rw [mul_one]
    exact (hD _ hs).le.trans (add_le_add hh le_rfl)
  rw [covered_fee hd hp]
  exact add_le_add hA le_rfl

theorem ceiling_limit {α : Type*} {l : Filter α} (d : ℕ)
    {T : α → ℝ} (hT : Tendsto T l (𝓝 t)) (ht : 0 < t) :
    Tendsto (fun a => ceiling d (T a)) l (𝓝 (ceiling d t)) := by
  have h := ((speed hT).pow 2)
  have hu : 0 < Axial.s (Axial.timeX t) := by rw [← scale_eq];exact (scale_range ht).1
  exact ((((clock hT).const_mul (order d + 2)).mul h).div
    (tendsto_const_nhds.sub h) hu.ne').const_mul 2

#print axioms success_of_gap

end Vicinity

end Dual

end
end Landau.Sharp
