module
public import Sharp.TriEntropy28Frame
public import Sharp.TriEntropy28Join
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

theorem boostVec_zero (Y V : Point3) : boostVec 0 Y V = V := by
  funext i
  simp [boostVec]

theorem boostMat_zero (C P : TriGauss.Mat) : boostMat 0 C P = P := by
  rw [boostMat_eq]
  simp

theorem restore_frame (h : Admissible q δ η) (hn : 0 < N) (hz : z ∈ Icc (0:ℝ) 1)
    (Y H : Draw N → Point3) :
    ∀ᶠ r in 𝓝 z, FrameAt (chance N) 0 (mixedCov q δ η N) (fun _ => mixedSlope q η N)
      (fun _ => Y) 0 (fun _ => H) 0 r := by
  filter_upwards [mixed_near h.clock hn h.deficit h.split hz] with x hx
  refine ⟨⟨chance_nonneg N,chance_sum N,hx⟩,mixed_symmetric q η N,
    fun i => ?_,fun i => ?_,fun i => ?_,
    fun _ _ _ => continuousAt_const,fun _ _ => continuousAt_const,fun _ _ => continuousAt_const⟩
  · rw [boostMat_zero]
    exact mixed_deriv h.clock δ η x i
  · rw [boostVec_zero]
    exact fun j => hasDerivAt_const _ _
  · rw [boostVec_zero]
    exact fun j => hasDerivAt_const _ _

theorem action_zero (w : Fin n → ℝ) (C : Fin n → TriGauss.Mat) (Y : Fin n → Point3) :
    action w C Y 0 = 0 := by
  simp [action,firstTerm3,numerator,dot3]

def restoreHot (q δ η : ℝ) (N : ℕ) (v : Tag) (z : ℝ) :=
  feedback (chance N) (mixedCov q δ η N z) (origin q v (angle q N))
    (hotOnly (vect q v (angle q N))) 0 (mixedSlope q η N)

def restoreSide (q δ η : ℝ) (N : ℕ) (v : Tag) (z : ℝ) :=
  feedback (chance N) (mixedCov q δ η N z) (origin q v (angle q N))
    (coldOnly (shifted q v (angle q N))) 0 (mixedSlope q η N)

theorem hot_shifted (q : ℝ) (v : Tag) (F : Rotation.Phase N) :
    hotOnly (shifted q v F) = hotOnly (vect q v F) :=
  hot_move _ (q^3 • label v.p v.r) (mul_zero _)

theorem restore_deriv (hd : Differential) (h : Admissible q δ η) (hn : 0 < N)
    (hz : z ∈ Icc (0:ℝ) 1) (v : Tag) :
    HasDerivAt (restoreAction q δ η N v) (restoreHot q δ η N v z + restoreSide q δ η N v z) z := by
  have hb := @hd _ _ _ _ _ _ _ _ _ _ (restore_frame h hn hz
    (origin q v (angle q N)) (shifted q v (angle q N)))
  apply hb.congr_deriv
  simp only [Pi.zero_apply,action_zero,zero_add]
  rw [(h.mixed_proper hn hz).feedback_split _ _ _ (mixed_symmetric q η N),hot_shifted]
  rfl

theorem Data.restore_deriv (hd : Differential) (h : Data p v t s l η) (hn : 0 < N)
    (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (restore p v s l η N)
      ((∑ i, p i * restoreHot (Rotation.root s) (s*l) η N (v i) z) +
       (∑ i, p i * restoreSide (Rotation.root s) (s*l) η N (v i) z)) z := by
  have hu := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    (TriEntropy.restore_deriv hd h.proper hn hz (v i)).const_mul (p i)
  simpa only [mul_add,Finset.sum_add_distrib] using! hu

#print axioms Data.restore_deriv

end TriEntropy
end
end Landau.Sharp
