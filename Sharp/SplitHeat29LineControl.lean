module
public import Sharp.SplitHeat29LineTest
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace BeamModel
open Turn Two Landau.Velocity.Walk
variable {i j k : Fin d} {T : ℝ} {G : Profile} {p : Space d}

variable {w z : ℝ} {C : ℝ → ℝ}

theorem Trial.derivative (h : Trial d G T w z C) (hd : 2 ≤ d) (k : Fin d)
    (ht : t ∈ Ioc 0 T) (hv : 0 < Line.cap d t) :
    HasDerivAt (path G d w z T)
      (baseRate d t (Orbit.clock.u t) (Orbit.clock.c t) (R d w z T t) (L d w z T t)
        (G.axial t) (G.H t) (G.speed t) (G.D t)) t := by
  have hs := Ioc_subset_Icc_self ht
  exact baseValue' hd k ht.1 hv ((Orbit.clock_valid T).derivative t hs)
    (h.axis t hs) (h.side t hs) w z T

theorem Trial.continuous (h : Trial d G T w z C) (hd : 2 ≤ d)
    (hs : Standard μ) (hk : AxialData μ k) :
    ContinuousOn (fun s => path G d w z T s + C s) (Icc 0 T) := by
  refine ContinuousOn.add ?_ h.cont
  intro t ht
  rcases ht.1.eq_or_lt with he|he
  · subst t
    refine ContinuousWithinAt.mono ?_ Icc_subset_Ici_self
    rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,path_zero]
    exact h.limit hd k
  exact (h.derivative hd k ⟨he,ht.2⟩ (cap_pos hd hs hk he)).continuousAt.continuousWithinAt

theorem Trial.cover (h : Trial d G T w z C) (hd : 2 ≤ d)
    (hs : Standard μ) (hk : AxialData μ k) (ht : t ∈ Ioc 0 T) :
    ∃ v, HasDerivAt (fun s => path G d w z T s + C s) v t ∧
      G.due (Orbit.clock.scheme μ k (Dual.axis k w z) T) μ k (Dual.axis k w z) T t
        (chordInfo μ 0 ((d:ℝ)/order d) t) ≤ v := by
  have hv := cap_pos hd hs hk ht.1
  obtain ⟨v,hv',hh⟩ := h.rate t ht
  refine ⟨_,(h.derivative hd k ht hv).add hv',?_⟩
  rw [due_eq (S:=Orbit.clock.scheme μ k (Dual.axis k w z) T) hd hs hk ht.1 rfl rfl rfl (BeamModel.weights k w z T t) h.pure]
  have hz := L_pos hd h.weights.1 h.weights.2 ht.2
  have hx := (Orbit.clock_valid T).positive _ ht
  unfold expense at hh
  rw [← projected hd ht.1 hv hx hz] at hh
  exact sub_le_iff_le_add'.mp hh

#print axioms Trial.continuous
#print axioms Trial.cover

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
