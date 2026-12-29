module
public import Sharp.TriEntropy28Values
public import Sharp.TriEntropy28Join
public import Sharp.TriEntropy28Weights
public import Sharp.TriEntropy28Angles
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

variable {B P : Draw N → TriGauss.Mat} {Y H V : Draw N → Point3} {L : ℝ}

/-- The square estimates are used before averaging over the labels.
This keeps the fourth moment of a *single* label out of the hypotheses
on the incoming cloud. -/
structure Moments : Prop where
  axial : ∀ {N : ℕ} {B P : Draw N → TriGauss.Mat} {L : ℝ},
    Proper (chance N) B → (∀ i, (P i).IsSymm) → 0 ≤ L →
    (∀ i, (B i)⁻¹ 0 0 ≤ 69/100) → ∀ (Y H V : Draw N → Point3),
      avg N (fun i => (H i 0)^2) ≤ L →
      avg N (fun i => (H i 0)^4) ≤ 3*L^2 →
      (feedback (chance N) B Y (hotOnly H) V P)^2 ≤ cost N B V P * (69/50*L)
  side : ∀ {N : ℕ} {B P : Draw N → TriGauss.Mat} {s L : ℝ},
    Proper (chance N) B → (∀ i, (P i).IsSymm) → 0 ≤ s → 0 ≤ L →
    avg N (fun i => (coldTraceInv (B i))^2) ≤ 14/3 →
    ∀ (Y H V : Draw N → Point3), avg N (fun i => (coldNormSq (H i))^2) ≤ 56*(s*L)^2 →
      (feedback (chance N) B Y (coldOnly H) V P)^2 ≤ cost N B V P * (28*s*L)
  hot : ∀ {N : ℕ} {B : Draw N → TriGauss.Mat} {L : ℝ},
    Proper (chance N) B → 0 ≤ L → (∀ i, (B i)⁻¹ 0 0 ≤ 69/100) →
    ∀ (Y H V : Draw N → Point3),
      avg N (fun i => (H i 0)^2) ≤ L →
      avg N (fun i => (H i 0)^4) ≤ 3*L^2 →
      (bias (chance N) B Y (hotOnly H) V)^2 ≤ cost N B V 0 * (207/100*L)
  cold : ∀ {N : ℕ} {B : Draw N → TriGauss.Mat} {L : ℝ},
    Proper (chance N) B → 0 ≤ L → avg N (fun i => coldTraceInv (B i)) ≤ 44/25 →
    ∀ (Y H V : Draw N → Point3), (∀ i, H i 0 = 0) →
      (∀ i, coldNormSq (H i) ≤ 2*L) →
      (bias (chance N) B Y H V)^2 ≤ cost N B V 0 * (88/25*L)

theorem length_multiple (a : ℝ) (Y : Point3) :
    lengthSq (a • Y) = a^2*lengthSq Y := by
  simp only [lengthSq,Pi.smul_apply,smul_eq_mul,mul_pow,mul_add]

theorem sweep_size (hq : q ∈ Ico (1/2:ℝ) 1) (w : Tag) (F : Rotation.Phase N) (i : Draw N) :
    coldNormSq (sweep q w.perp F i) ≤ 2*w.L := by
  have h0 := sweep_hot q w.perp F i
  rw [cold_norm,transverse_eq,h0,zero_pow (by decide : 2 ≠ 0),sub_zero]
  rw [sweep,length_multiple,length_cold,label_size]
  have hx : (q^3)^2 ≤ 1 :=
    pow_le_one₀ (pow_nonneg (by linarith only [hq.1]) 3)
      (pow_le_one₀ (by linarith only [hq.1]) hq.2.le)
  simp only [Tag.perp,neg_sq,Tag.L]
  linarith only [mul_le_mul_of_nonneg_right hx (add_nonneg (sq_nonneg w.r) (sq_nonneg w.p))]

theorem Data.hot_control (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s)
    (hr : Ready (Rotation.root u) N) (i : Draw N) :
    (commonCov (Rotation.root u) l N i)⁻¹ 0 0 ≤ 69/100 := by
  have hw : Estimates.width (Rotation.root u) ≤ 77/1521 := by
    rw [width_id (h.interval hu)];exact (h.interval hu).2
  exact (hr.axis_est h.window.low hw (h.bound_width hu) i).trans (by norm_num)

#print axioms sweep_size
#print axioms Data.hot_control

end TriEntropy
end
end Landau.Sharp
