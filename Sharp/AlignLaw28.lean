module
public import Sharp.AlignSystem28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Align

open Landau.Dynamics Landau.Velocity.Atom

variable {P : Space d ≃L[ℝ] Space d} {j : Fin d} {x y w : Space d} {c z u v : ℝ}

variable [NeZero d]

theorem law_eq (hp : Orthogonal P) (hd : 2 ≤ d) (hs : Standard μ)
    (y : Space d) (ht : 0 ≤ t) :
    (system P (prescribed μ) (prescribed_cont μ)).curve (Measure.dirac y) 1 t =
      tagLaw μ y 1 t := by
  have hl : LinearLaw (prescribed μ)
      ((system P (prescribed μ) (prescribed_cont μ)).curve (Measure.dirac y) 1) := by
    refine (affine (prescribed_cont μ) P).controlled.linearLaw (dirac_second y)
      zero_lt_one hd ?_
    intro u hu φ hφ
    rw [op_eq _ _ hp]
    exact maxwell_op hd _ (hs.prescribed_allowed hd hu) hφ
  exact CommonLinear.prescribed_unique hs hl
    (CommonLinear.prescribed_law hd hs (dirac_second y) zero_lt_one)
    (by rw [tagLaw,System.curve_zero,System.curve_zero]) ht

variable (E : Experiment d)

def point (E : Experiment d) (μ : Measure (Space d)) (t : ℝ) (x : Space d) (w : Records d) :=
  E.flow (physical_affine μ) t (w,x)

def coupled (E : Experiment d) (P : Space d ≃L[ℝ] Space d) (μ : Measure (Space d))
    (t : ℝ) (y : Space d) (w : Records d) :=
  E.flow (affine (prescribed_cont μ) P) t (w,y)

theorem preserving {S : Walk.System d} (h : S.Affine) (ht : 0 ≤ t) (x : Space d) :
    MeasurePreserving (fun w => E.flow h t (w,x)) E.P (S.curve (Measure.dirac x) 1 t) := by
  refine ⟨(E.flow_meas _ _).comp (measurable_id.prodMk measurable_const),?_⟩
  have he := E.flow_law h (dirac_second x) ht
  rw [Measure.prod_dirac,Measure.map_map (E.flow_meas _ _) (by fun_prop)] at he
  exact he

theorem point_law (μ : Measure (Space d)) (ht : 0 ≤ t) (x : Space d) :
    MeasurePreserving (point E μ t x) E.P (tagLaw μ x 1 t) :=
  preserving E (physical_affine μ) ht x

theorem coupled_law (hp : Orthogonal P) (hd : 2 ≤ d) (hs : Standard μ)
    (ht : 0 ≤ t) (y : Space d) :
    MeasurePreserving (coupled E P μ t y) E.P (tagLaw μ y 1 t) := by
  rw [← law_eq hp hd hs y ht]
  exact preserving E _ ht y

#print axioms coupled_law

end Align

end
end Landau.Sharp
