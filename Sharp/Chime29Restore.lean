module
public import Sharp.Glide29Packet
public import Sharp.Sway29Origin
public import Sharp.Sway29Aggregate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Chime
variable {d : ℕ}

open Glide Sway Flex
variable {n m : ℕ} {j : Fin d} {y f : ℝ} {R : Track n d} {S : Track n d}
variable {ι : Type*} [Fintype ι] {p : ι → ℝ}

/-- Physical packet from a track that observes X/y with motion 2H/y. -/
def restore (y : ℝ) (S : Track n d) : Packet d :=
  ⟨n,S.w,fun i => changeCov (fun _ => y) (S.C 1 i),
    fun i => changeVec (fun _ => y) (S.Y 1 i),fun i => y*S.H i⟩

theorem restore_cost (hy : 0 < y) (h : Proper S.w (S.C 1)) (j : Fin d) :
    (restore y S).cost j = S.value j 1 := by
  have ht := h.change_action (L := fun _ => y) (fun _ => hy) (S.Y 1) (aim j S.H)
  have he : (fun i => changeVec (fun _ => y) (aim j S.H i)) =
      aim j (fun i => y*S.H i) := by
    funext i k
    rw [change_coord]
    by_cases hj : j=k
    · simp [hj,aim]
    simp [aim,hj]
  rw [he] at ht
  exact ht

/-- A diagonal change of coordinates and a deterministic translation
join tracks at their shared endpoint. The scalar motion is unchanged. -/
structure Joined (j : Fin d) (f y : ℝ) (R S : Track n d) : Prop where
  weights : R.w = S.w
  motion : R.H = S.H
  affine : ∃ (L b : Space d), (∀ i, 0 < L i) ∧ L j = f ∧
    R.C y = (fun i => changeCov L (S.C 0 i)) ∧
    R.Y y = (fun i => changeVec L (S.Y 0 i)+b)

theorem Joined.value (h : Joined j f y R S) (hp : Proper S.w (S.C 0)) :
    S.value j 0 = f*R.value j y := by
  obtain ⟨L,b,hl,hf,hc,hy⟩ := h.affine
  unfold Track.value
  rw [h.weights,h.motion,← hf,hc,hy]
  exact (hp.axis_affine hl (S.Y 0) S.H b j).symm

theorem joined {R S : ι → Track n d} (p : ι → ℝ)
    (hj : ∀ i, Joined j f y (R i) (S i)) (hp : ∀ i, Proper (S i).w ((S i).C 0)) :
    Sway.average p S j 0 = f * Sway.average p R j y := by
  unfold Sway.average
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [(hj i).value (hp i),mul_left_comm]

#print axioms restore_cost
#print axioms joined

end Chime
end
end Landau.Sharp
