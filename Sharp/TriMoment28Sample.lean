module
public import Sharp.TriMoment28Deck
public import Sharp.TriMoment28Pose
public import Sharp.TriMoment28Swing
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation
open scoped Matrix
variable {N : ℕ}

structure Tag where
  a : ℝ
  p : ℝ
  r : ℝ

def Tag.L (v : Tag) : ℝ := (v.p^2+v.r^2)/2
def Tag.axis (v : Tag) : ℝ := v.a^2/3
def Tag.perp (v : Tag) : Tag := ⟨v.a,-v.r,v.p⟩
def Tag.dilate (v : Tag) (z : ℝ) : Tag := ⟨v.a,z*v.p,z*v.r⟩

theorem Tag.L_nonneg (v : Tag) : 0 ≤ v.L := by unfold Tag.L; positivity
theorem Tag.axis_nonneg (v : Tag) : 0 ≤ v.axis := by unfold Tag.axis; positivity
theorem Tag.L_perp (v : Tag) : v.perp.L = v.L := by simp [Tag.L,Tag.perp,add_comm]

abbrev Phase (N : ℕ) := BoolPattern N → ℝ

def origin (q : ℝ) (v : Tag) (F : Phase N) (i : Draw N) :=
  position q N v.a v.p v.r (F (coin N i)) (plane N i)

def vect (q : ℝ) (v : Tag) (F : Phase N) (i : Draw N) :=
  turned q N v.p v.r (F (coin N i)) (plane N i)

def fast (q : ℝ) (v : Tag) (F D : Phase N) (i : Draw N) :=
  moving q N v.a v.p v.r (F (coin N i)) (D (coin N i)) (plane N i)

def directValue (q : ℝ) (v : Tag) (F : Phase N) (i : Draw N) :=
  directTest q N v.p v.r (F (coin N i)) (plane N i) 0

def sweep (q : ℝ) (v : Tag) (F : Phase N) (i : Draw N) :=
  q^3 • (Rotation.cold (F (coin N i)) *ᵥ label v.p v.r)

def remainderVec (q : ℝ) (v : Tag) (F : Phase N) (i : Draw N) :=
  vect q v F i - sweep q v F i

def shifted (q : ℝ) (v : Tag) (F : Phase N) (i : Draw N) :=
  vect q v F i - q^3 • label v.p v.r

theorem Ready.vect_second (h : Ready q N) (v : Tag) (F : Phase N) :
    avg N (fun i => (vect q v F i 0)^2) ≤ v.L :=
  avg_const (f:=fun τ σ => (turned q N v.p v.r (F τ) σ 0)^2)
    (fun τ => h.turned_second v.p v.r (F τ))

theorem Ready.vect_fourth (h : Ready q N) (v : Tag) (F : Phase N) :
    avg N (fun i => (vect q v F i 0)^4) ≤ 3*v.L^2 :=
  avg_const (f:=fun τ σ => (turned q N v.p v.r (F τ) σ 0)^4)
    (fun τ => h.turned_fourth v.p v.r (F τ))

theorem Ready.direct_second (h : Ready q N) (v : Tag) (F : Phase N) :
    avg N (fun i => (directValue q v F i)^2) ≤ 89/1000*v.L :=
  avg_const (f:=fun τ σ => (directTest q N v.p v.r (F τ) σ 0)^2)
    (fun τ => h.direct_estimate v.p v.r (F τ))

theorem Ready.vect_cost (h : Ready q N) (v : Tag) (F : Phase N) :
    avg N (fun i => bill (metric q N (plane N i)) (vect q v F i)) ≤ 5/3*v.L :=
  avg_const (f:=fun τ σ => bill (metric q N σ) (turned q N v.p v.r (F τ) σ))
    (fun τ => h.turned_angle v.p v.r (F τ))

theorem Ready.fast_cost (h : Ready q N) (v : Tag) (F D : Phase N)
    (hd : Arc.uniform (fun τ => (D τ)^2) ≤ c) :
    avg N (fun i => bill (metric q N (plane N i)) (fast q v F D i)) ≤
      (2/5)*v.axis + (59/100+(5/3)*c)*v.L := by
  refine avg_estimate (f:=fun τ σ =>
    bill (metric q N σ) (moving q N v.a v.p v.r (F τ) (D τ) σ))
    (g:=fun τ => (2/5)*v.axis+(59/100+(5/3)*(D τ)^2)*v.L)
    (fun τ => h.moving_bound _ _ _ _ _) ?_
  simp only [mul_comm _ v.L,Angular.uniform_add,Angular.uniform_const,Angular.uniform_scale]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by norm_num))) v.L_nonneg)

theorem Ready.remainder_second (h : Ready q N) (v : Tag) (F : Phase N) :
    avg N (fun i => transverse (remainderVec q v F i)) ≤ Estimates.width q ^ 2*v.L/2 := by
  have he (i : Draw N) : transverse (remainderVec q v F i) =
      transverse (centered q N (plane N i) (Rotation.cold (F (coin N i)) *ᵥ label v.p v.r)) := by
    simp only [transverse,remainderVec,sweep,vect,turned,centered,Pi.sub_apply,twist_eq,
      ray_transverse h.clock N _ _ _ 1 (by decide),ray_transverse h.clock N _ _ _ 2 (by decide)]
  simp only [he]
  refine avg_const (f:=fun τ σ => transverse (centered q N σ (Rotation.cold (F τ) *ᵥ label v.p v.r)))
    (fun τ => ?_)
  have hh := centered_second ⟨h.clock.1,h.clock.2.le⟩ h.mesh
    (Rotation.cold (F τ) *ᵥ label v.p v.r) (by rw [cold_hot];rfl)
  rw [length_cold,label_size] at hh
  unfold Tag.L
  linarith only [hh]

theorem Ready.shifted_fourth (h : Ready q N) (v : Tag) :
    avg N (fun i => transverse (shifted q v (Angular.angle q N) i)^2) ≤
      56*(Estimates.width q * v.L)^2 := by
  have he (i : Draw N) : transverse (shifted q v (Angular.angle q N) i) =
      transverse (totalSide q N (plane N i) (Angular.angle q N (coin N i)) (label v.p v.r)) := by
    simp only [transverse,shifted,vect,turned,totalSide,Pi.sub_apply,twist_eq,
      ray_transverse h.clock N _ _ _ 1 (by decide),ray_transverse h.clock N _ _ _ 2 (by decide)]
  simp only [he]
  rw [avg_split N (fun τ σ => transverse (totalSide q N σ (Angular.angle q N τ) (label v.p v.r))^2)]
  have hh := total_fourth ⟨h.clock.1,h.clock.2.le⟩ h.mesh (label v.p v.r) rfl
  rw [label_size] at hh
  unfold Tag.L
  linarith only [hh]

end Rotation

#print axioms Rotation.Ready.fast_cost
#print axioms Rotation.Ready.remainder_second
#print axioms Rotation.Ready.shifted_fourth

end
end Landau.Sharp.TriMoment
