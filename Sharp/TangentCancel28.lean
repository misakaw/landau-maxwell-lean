module
public import Sharp.TangentPositions28
public import Sharp.TangentFunctional28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


def primitive (q : ℕ) (a b x : ℝ) :=
  a/(q*width q a) * (b*(horizontal q a*x)+(horizontal q a*x)^2/2)

def adjust (j : Fin (q+1)) (v : Space (q+1)) (s : ℝ) (x : Space q) :=
  v j*s + ∑ i, primitive q (v j) (side j v i) (x i)

theorem correction_scaled (j : Fin (q+1)) (v : Space (q+1)) (s : ℝ) (x : Space q) :
    correction j v s (horizontal q (v j) • x) = adjust j v s x := by
  simp only [correction,adjust,primitive,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]

theorem primitive_sub (hq : 0 < q) (a b x y : ℝ) :
    primitive q a b y - primitive q a b x =
      (a/(q*width q a) * (horizontal q a*(y-x)))*(horizontal q a*x+b) + a/q*(y-x)^2 := by
  rw [← delta_compensator hq a (y-x)]
  unfold primitive
  ring

theorem rescale_offset (hq : 0 < q) (a b x : ℝ) :
    (horizontal q a * x + b) / Real.sqrt (width q a) =
      b / Real.sqrt (width q a) + Real.sqrt 2 * x := by
  have hp := width_pos hq a
  unfold horizontal
  field_simp
  ring

/-- The correlation with the transverse Brownian motion disappears.
The remaining quadratic term is retained, including its sign. -/
theorem primitive_cancel (hq : 0 < q) (a b x y u w : ℝ)
    (h : y-x = cosMix q a*u+sinMix q a*w) :
    -Real.sqrt (2/q)*w*(horizontal q a*x+b) +
        (primitive q a b y - primitive q a b x) =
      height q * ((b / Real.sqrt (width q a) + Real.sqrt 2 * x) *
        (sinMix q a*u - cosMix q a*w)) + a/q*(y-x)^2 := by
  have he := mix_hot hq a u w
  rw [← h] at he
  rw [primitive_sub hq,← add_assoc,← add_mul,he,← rescale_offset hq]
  ring

variable (E : Experiment (q+1))

theorem projected_cancel (hq : 0 < q) (j : Fin (q+1)) (v : Space (q+1)) (s t : ℝ)
    (w : Records (q+1)) (i : Fin q) :
    -Real.sqrt (2/q)*dot (angular j (j.succAbove i)) (brownStep E.brown s t w) *
        (horizontal q (v j)*D E j (v j) s w i+side j v i) +
      (primitive q (v j) (side j v i) (D E j (v j) t w i) -
       primitive q (v j) (side j v i) (D E j (v j) s w i)) =
      height q * ((offset j v i + Real.sqrt 2 * D E j (v j) s w i) *
        (F E j (v j) t w (some i) - F E j (v j) s w (some i))) +
        v j/q * (D E j (v j) t w i - D E j (v j) s w i)^2 := by
  rw [F_sub]
  exact primitive_cancel hq _ _ _ _ _ _ (D_sub E j (v j) s t w i)

end Tangent

end
end Landau.Sharp
