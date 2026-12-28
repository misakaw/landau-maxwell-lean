module
public import Sharp.Slide28Jump
public import Sharp.Slide28Radius
public import Sharp.Slide28TailLarge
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

namespace Prompt.Slide
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

open Landau.Velocity.Walk

variable {ι : Type} [Fintype ι] {C : Cloud ι 3}

/-- This condition only involves a fixed prescription, and the entropy
of two single-label kernels. -/
def breach (ρ : Measure (Space 3)) (k : Fin 3) (t A : ℝ) (v : Space 3) : Prop :=
  let δ := diffusivity ρ k
  let u := r2 (Shift.off k v)
  |v k| < A ∧ δ^2*Axial.timeX t < u ∧ u < 1024*Axial.timeX t ∧
    cost t δ u < change ρ t k v

def Detector (A : ℝ) : Prop :=
  ∀ ρ : Measure (Space 3), Standard ρ → ∀ t, 0 < t → t ≤ 1/2 →
    ∀ (k : Fin 3) (v : Space 3), 0 < diffusivity ρ k →
      exceptional ρ t k v → breach ρ k t A v

theorem detector : ∃ A > 0, Detector A := by
  obtain ⟨A,hA,hh⟩ := bounded_axis
  refine ⟨A,hA,?_⟩
  intro ρ hn t ht hb k v hd hv
  obtain ⟨hp,hm⟩ := sandwich (Axial.timeX_pos ht) hd (r2_nonneg (Shift.off k v))
    (hv.wins ht hd.le) (side_sq hn ht hb k v)
  exact ⟨hh ρ hn t ht hb k v hv,hp,hm,hv.jump hn ht hb⟩

theorem Detector.find {A : ℝ} (hA : Detector A) (hn : Standard C.start)
    (ht : 0 < t) (hb : t ≤ 1/2) (hd : 0 < diffusivity C.start k)
    (he : threshold t (diffusivity C.start k) < deriv (Shift.cloudEnergy C k t) 1) :
    ∃ i, exceptional C.start t k (C.z i) ∧ breach C.start k t A (C.z i) := by
  obtain ⟨i,hi⟩ := select hn ht hb he
  exact ⟨i,hi,hA _ hn _ ht hb _ _ hd hi⟩

theorem breach.gap {ρ : Measure (Space 3)} {A : ℝ} {v : Space 3}
    (h : breach ρ k t A v) (ht : 0 < t) :
    diffusivity ρ k/8 < change ρ t k v := by
  apply lt_of_le_of_lt _ h.2.2.2
  have hp := Axial.timeX_pos ht
  have hu := r2_nonneg (Shift.off k v)
  exact le_add_of_nonneg_left (by positivity)

#print axioms detector
#print axioms Detector.find
#print axioms breach.gap

end Prompt.Slide

end Dual

end
end Landau.Sharp
