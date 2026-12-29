module
public import Sharp.TriEntropy28Transfer
public import Sharp.TriEntropy28Physical
public import Sharp.TriEntropy28Support
public import Sharp.TriMoment28QPath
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

open TriMoment TriMoment.Rotation
open TriMoment.Angular (angle)
variable {q δ η : ℝ} {N : ℕ}

def relativeCap (q δ : ℝ) (v : Tag) :=
  (floorCov q δ)⁻¹ * (4*(q^4 * lengthSq (Real.sqrt (Estimates.width q) • label v.p v.r))) / 2

theorem diff_le (X Y : Point3) :
    lengthSq (X-Y) ≤ 2*lengthSq X + 2*lengthSq Y := by
  simp only [lengthSq,Pi.sub_apply]
  linarith only [sq_nonneg (X 0+Y 0),sq_nonneg (X 1+Y 1),sq_nonneg (X 2+Y 2)]

theorem Admissible.spd (h : Admissible q δ η) (hn : 0 < N) :
    Proper (chance N) (mixedCov q δ η N 1) :=
  (h.proper hn).chart (width_pos h.clock)

theorem Admissible.cap (h : Admissible q δ η) (hn : 0 < N) (v : Tag) (F : Rotation.Phase N) :
    Capped (mixedCov q δ η N 1) (vect q v F) (relativeCap q δ v) := by
  intro i j
  let V := Real.sqrt (Estimates.width q) • label v.p v.r
  have hb := diff_le (physicalMean q N V F i) (physicalMean q N V F j)
  rw [physical_length h.band hn,physical_length h.band hn] at hb
  have hv : lengthSq (physicalMean q N V F i - physicalMean q N V F j) ≤
      4*(q^4 * lengthSq V) := by linarith only [hb]
  change halfBill (rescale (Estimates.width q) (raw q δ η N j))
    (vect q v F i-vect q v F j) ≤ _
  rw [vect_chart,vect_chart,← Matrix.mulVec_sub,bill_chart (width_pos h.clock) ((h.proper hn).spd j)]
  exact (h.half_le hn j (physicalMean q N V F i - physicalMean q N V F j)).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr h.floor_pos.le)) (by norm_num))

def treeEntropy (q δ η : ℝ) (N : ℕ) (v : Tag) (z : ℝ) :=
  entropy (chance N) (raw q δ η N)
    (physicalMean q N ((v.dilate z).launch (Estimates.width q)) (angle q N))

def treeAction (q δ η : ℝ) (N : ℕ) (v : Tag) :=
  action (chance N) (mixedCov q δ η N 1)
    (origin q v (angle q N)) (vect q v (angle q N))

theorem Admissible.change_chart (h : Admissible q δ η) (hn : 0 < N) (v : Tag) (z : ℝ) :
    entropy (chance N) (mixedCov q δ η N 1) (origin q (v.dilate z) (angle q N)) =
      treeEntropy q δ η N v z + Real.log ((Estimates.width q)^2) := by
  have he := (h.proper hn).entropy_chart (width_pos h.clock) (v.a • axial (q^4))
    (physicalMean q N ((v.dilate z).launch (Estimates.width q)) (angle q N))
  have ho : origin q (v.dilate z) (angle q N) = fun i =>
      linearChart (Estimates.width q) (v.a • axial (q^4))
        (physicalMean q N ((v.dilate z).launch (Estimates.width q)) (angle q N) i) :=
    funext fun i => origin_chart q (v.dilate z) _ i
  rw [ho]
  exact he

theorem Admissible.tree_support (h : Admissible q δ η) (hn : 0 < N) (v : Tag) (z : ℝ) :
    treeEntropy q δ η N v 1 + (z-1)*treeAction q δ η N v -
      relativeCap q δ v*(z-1)^2 ≤ treeEntropy q δ η N v z := by
  have h₁ := h.change_chart hn v 1
  rw [show v.dilate 1 = v by simp [Tag.dilate]] at h₁
  have he := (h.spd hn).support (h.cap hn v (angle q N)) (origin q v (angle q N)) (z-1)
  have hi : translated (origin q v (angle q N)) (vect q v (angle q N)) (z-1) =
      origin q (v.dilate z) (angle q N) :=
    funext fun i => (origin_dilate q v _ i z).symm
  rw [hi,h.change_chart hn,h₁] at he
  unfold treeAction
  linarith only [he]

#print axioms Admissible.cap
#print axioms Admissible.tree_support

end TriEntropy
end
end Landau.Sharp
