module
public import Sharp.TriEntropy28Band
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Velocity.Walk
open Landau.Angular Landau.Sharp.Dual Landau.Sharp.Dual.Prompt
open TriMoment TriMoment.Rotation
variable {ι : Type} [Fintype ι] {A : Cloud ι 3} {μ : Measure (Space 3)}
variable {s t l δ η : ℝ}

variable {p : ι → ℝ} {v : ι → Tag} {u ε : ℝ}

open TriMoment.Angular (angle)
variable {N : ℕ} {z q Q : ℝ}

open scoped MatrixOrder
variable {a b c d : ℝ}

def spanLength (w : Tag) := Real.sqrt (2*w.L)

def rangeBound (a : ℝ) (w : Tag) :=
  1+|w.a| * (a⁻¹*2) + a⁻¹*spanLength w + spanLength w

theorem span_nonneg (w : Tag) : 0 ≤ spanLength w := Real.sqrt_nonneg _
theorem span_sq (w : Tag) : spanLength w ^ 2 = w.p^2+w.r^2 := by
  rw [spanLength,Real.sq_sqrt (mul_nonneg (by norm_num) w.L_nonneg),Tag.L]
  ring

theorem span_perp (w : Tag) : spanLength w.perp = spanLength w := by
  rw [spanLength,Tag.L_perp];rfl

theorem bound_perp (a : ℝ) (w : Tag) : rangeBound a w.perp = rangeBound a w := by
  rw [rangeBound,span_perp];rfl

theorem range_one (ha : 0 < a) (w : Tag) : 1 ≤ rangeBound a w := by
  have hr := span_nonneg w
  unfold rangeBound
  linarith only [hr,show 0 ≤ |w.a| * (a⁻¹*2) by positivity,
    show 0 ≤ a⁻¹*spanLength w by positivity]

namespace Band

theorem scale_vec (h : Band a u l) {X : Point3} (hx : VecCap b X) :
    VecCap (a⁻¹*b) (scaleInv u *ᵥ X) := by
  intro j
  rw [expand_entry,abs_mul]
  exact mul_le_mul (h.inv_factor j) (hx j) (abs_nonneg _) (inv_nonneg.mpr h.left.le)

theorem linear_le (h : Band a u l) (hn : 0 < N) (σ : Pattern N) (X : Point3) :
    lengthSq (linear (Rotation.root u) N N σ *ᵥ X) ≤ lengthSq X := by
  rw [length_linear h.near.band hn,Arc.clock_end _ hn,root_pow h.one]
  have hp : 0 ≤ lengthSq X := by unfold lengthSq; positivity
  linarith only [mul_nonneg h.pos.le hp]

theorem axis (h : Band a u l) (hn : 0 < N) (w : Tag) (σ : Pattern N) :
    VecCap (rangeBound a w) (w.a • axialMean (Rotation.root u) N σ) := by
  have hu : VecCap 1 (col (Rotation.root u) N σ 0) := by
    refine cap_of_square zero_le_one ((h.linear_le hn σ (initialVec 0)).trans ?_)
    norm_num [lengthSq,initialVec,vec,TriMoment.initial,startState]
  have ha : VecCap 1 (Rotation.axial ((Rotation.root u)^4)) := by
    intro j
    have hh := abs_le.mpr (show -(1:ℝ) ≤ (Rotation.root u)^4 ∧ (Rotation.root u)^4 ≤ 1 by
      rw [root_pow h.one]
      constructor <;> linarith only [h.one,h.pos])
    fin_cases j
    · exact hh
    · norm_num [Rotation.axial]
    · norm_num [Rotation.axial]
  rw [axialMean,hotMean,width_id h.width]
  have hx := (h.scale_vec (hu.sub ha)).scale w.a
  refine hx.enlarge ?_
  have hp := h.left
  have hr := span_nonneg w
  unfold rangeBound
  linarith only [hr,show 0 ≤ a⁻¹*spanLength w by positivity]

theorem leg_cap (h : Band a u l) (hn : 0 < N) (w : Tag) (σ : Pattern N) :
    VecCap (rangeBound a w) (leg (Rotation.root u) w σ) := by
  have hl := h.linear_le hn σ (label w.p w.r)
  rw [label_size,← span_sq] at hl
  have hr := span_nonneg w
  have hb := h.scale_vec (cap_of_square hr hl)
  rw [leg,ray_eval,sideMean,width_id h.width]
  refine (hb.scale _).enlarge ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have hp := h.left
  have hs : Real.sqrt u ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using h.one⟩
  unfold rangeBound
  linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ a⁻¹*spanLength w by positivity),
    hr,show 0 ≤ |w.a| * (a⁻¹*2) by positivity]

theorem seed_cap (h : Band a u l) (w : Tag) :
    VecCap (rangeBound a w) (seed (Rotation.root u) w) := by
  have hr := span_nonneg w
  have hb : VecCap (spanLength w) (label w.p w.r) :=
    cap_of_square hr (by rw [span_sq,label_size])
  have hq := h.near.band
  have hp := h.left
  have h1 : 0 ≤ Rotation.root u := by linarith only [hq.1]
  unfold seed
  refine (hb.scale _).enlarge ?_
  rw [abs_of_nonneg (pow_nonneg h1 3)]
  unfold rangeBound
  have hm : Rotation.root u ^ 3 ≤ 1 := pow_le_one₀ h1 hq.2
  linarith only [mul_le_mul_of_nonneg_right hm hr,show 0 ≤ a⁻¹*spanLength w by positivity,
    show 0 ≤ |w.a| * (a⁻¹*2) by positivity]

end Band

#print axioms Band.axis
#print axioms Band.leg_cap
#print axioms Band.seed_cap

end TriEntropy
end
end Landau.Sharp
