module
public import Sharp.Energy28Value
public import Landau.ConditionalMoments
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
variable {n m l : ℕ} {f g : Space d → ℝ} {i j k : Fin d}

namespace SplitHeat

/-- A scalar estimate on a single branch. It is local in the coordinate,
with no isotropy requirement on the covariance. -/
def ScoreBound (μ : Measure (Space d)) (i : Fin d) (I : ℝ) : Prop :=
  ∀ {n : ℕ} {f : Scalar d}, Poly n f → ∀ a w : ℝ, 0 < w →
    2*a*(∫ x, D i f x ∂μ) ≤
      (1/w)*(∫ x, (f x)^2 ∂μ) + w*a^2*I

variable {v : Scalar d}

theorem score_of_tag [IsProbabilityMeasure (law v)] (hv : TagFields v)
    (ht : Tails (law v)) (i : Fin d) : ScoreBound (law v) i (info v i) := by
  intro n f hf a w hw
  have hh : Mean (law v) (∫ x, D i f x ∂law v) (fun x => f x * (-D i v x)) :=
    hv.test (MeasurePreserving.id _) (.inl i) hf.smooth (ht.lp hf) (ht.poly (hf.dx i))
  have hs : Mean (law v) (info v i) (fun x => D i v x * D i v x) := by
    have hp : MemLp (D i v) 2 (law v) := hv.field (.inl i)
    exact ⟨hp.integrable_mul hp,rfl⟩
  have ht' : Mean (law v) (∫ x, (f x)^2 ∂law v) (fun x => (f x)^2) :=
    ⟨ht.poly (hf.pow 2),rfl⟩
  refine (hh.scale (2*a)).le_of_le ((ht'.scale (1/w)).add (hs.scale (w*a^2))) ?_
  intro x
  have he := div_nonneg (sq_nonneg (f x + w*a*D i v x)) hw.le
  field_simp at he ⊢
  linarith only [he]

#print axioms score_of_tag

end SplitHeat
end Dual
end
end Landau.Sharp
