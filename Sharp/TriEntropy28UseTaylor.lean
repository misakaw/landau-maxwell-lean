module
public import Sharp.TriEntropy28Obs
public import Sharp.TriEntropy28Accuracy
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

variable {K α β : ℝ}
open TriMoment.Angular (Remainder)

def TaylorAt (B K : ℝ) : Prop :=
    ∀ (Q : TriGauss.Mat) (m b c H J : Point3) (p : Point3 → Point3) (α β : ℝ),
      Q.PosDef → MatCap B Q → MatCap B Q⁻¹ →
      VecCap B m → VecCap B b → VecCap B c → VecCap B H → VecCap B J →
      ObsCap B p → α ∈ Icc (0:ℝ) 1 → β ∈ Icc (0:ℝ) 1 →
      Remainder K (angularProbe Q m b c H J p α β) (angularSlope Q m b c H J p α β)

def ceiling (a : ℝ) (w : Tag) :=
  max 1 (max (box a) (max (rangeBound a w) (scoreCap (box a) (3*rangeBound a w))))

theorem ceiling_one (a : ℝ) (w : Tag) : 1 ≤ ceiling a w := le_max_left _ _
theorem ceiling_box (a : ℝ) (w : Tag) : box a ≤ ceiling a w :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem ceiling_leg (a : ℝ) (w : Tag) : rangeBound a w ≤ ceiling a w :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
theorem ceiling_score (a : ℝ) (w : Tag) :
    scoreCap (box a) (3*rangeBound a w) ≤ ceiling a w :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem ObsCap.enlarge {p : Point3 → Point3} (hp : ObsCap a p) (ha : a ≤ b) : ObsCap b p :=
  ⟨hp.1,fun x j => (hp.2 x j).trans
    (mul_le_mul_of_nonneg_right ha (add_nonneg zero_le_one (r2_nonneg _)))⟩

theorem Band.test (h : Band a u l) (w : Tag) (hn : 0 < N)
    (hk : TaylorAt (ceiling a w) K) (hα : α ∈ Icc (0:ℝ) 1) (hβ : β ∈ Icc (0:ℝ) 1)
    (F : Rotation.Phase N) (σ : Pattern N) (H J : Point3)
    (hh : VecCap (rangeBound a w) H) (hj : VecCap (rangeBound a w) J) :
    let q := Rotation.root u
    let P := Q1 q l N σ
    let m := w.a • axialMean q N σ
    let b := leg q w σ
    let c := leg q w.perp σ
    let obs := observation (chance N) (commonCov q l N) (origin q w F)
    Remainder K (angularProbe P m b c H J obs α β)
      (angularSlope P m b c H J obs α β) := by
  obtain ⟨hp,hb,hi⟩ := h.pattern hn σ
  have hc := h.leg_cap hn w.perp σ
  rw [bound_perp] at hc
  exact hk _ _ _ _ _ _ _ _ _ hp (hb.enlarge (ceiling_box _ _)) (hi.enlarge (ceiling_box _ _))
    ((h.axis hn w σ).enlarge (ceiling_leg _ _)) ((h.leg_cap hn w σ).enlarge (ceiling_leg _ _))
    (hc.enlarge (ceiling_leg _ _)) (hh.enlarge (ceiling_leg _ _)) (hj.enlarge (ceiling_leg _ _))
    ((h.obs hn w F).enlarge (ceiling_score _ _)) hα hβ

#print axioms Band.test

end TriEntropy
end
end Landau.Sharp
