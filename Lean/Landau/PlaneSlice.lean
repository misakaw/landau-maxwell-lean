module

public import Landau.PlaneParts
public import Landau.PlaneFields

@[expose] public section

/-!
# Realization of the planar moment tuple in L²(exp(u) dv)

This file eliminates the abstract Products and Parts premises from
the planar inequality. All entries are computed from u itself.
-/

namespace Landau.Velocity.Regular
open MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {d : ℕ} {u : Space d → ℝ} [IsProbabilityMeasure (law u)]
  (h : Regular u) (i j : Fin d)

/-- The eighteen L² functions used in (14) and (17). -/
def fields : Plane.Fields (Lp ℝ 2 (law u)) where
  one := (memLp_const (μ := law u) (p := 2) (1:ℝ)).toLp _
  v1 := (h.velocity i).toLp _
  v2 := (h.velocity j).toLp _
  p1 := (h.score i).toLp _
  p2 := (h.score j).toLp _
  F := (h.spin i j).toLp _
  h1 := (h.hess i i).toLp _
  h2 := (h.hess j j).toLp _
  k := (h.hess i j).toLp _
  omega := (h.second i j i j).toLp _
  F1 := (h.grad i j i).toLp _
  F2 := (h.grad i j j).toLp _
  p1sq := (h.p_sq i).toLp _
  p2sq := (h.p_sq j).toLp _
  Fsq := (h.F_sq i j).toLp _
  p12 := (h.pp i j).toLp _
  p1F := (h.pF i j i).toLp _
  p2F := (h.pF i j j).toLp _

theorem products (ht : temp u i = 2 - temp u j) :
    (h.fields i j).Products (temp u j) := by
  constructor <;> simp only [fields,← bracket_inner]
  · simp [bracket]
  · exact ht
  · rfl
  · simp [bracket,pow_two]
  · simp [bracket,pow_two]
  · simp [bracket,pow_two]
  all_goals
    unfold bracket
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    dsimp only
    ring

theorem parts (hij : i ≠ j) : (h.fields i j).Parts := by
  constructor <;> simp only [fields,← bracket_inner]
  · exact h.vp i
  · exact h.vp j
  · exact h.mean_hess i
  · exact h.mean_hess j
  · exact h.mean_spin i j
  · exact h.rot_coord i j
  · exact h.cross_left i j
  · exact h.cross_right i j
  · exact h.cross_spin i j
  · exact h.velocity_F i j i j hij
  · exact h.velocity_F i j j i hij.symm
  · exact h.cube_score i
  · exact h.cube_score j
  · exact h.cube_spin i j
  · exact h.cross_score i j
  · have he := h.cross_score j i
    have he₁ : D j (D i u) = D i (D j u) := funext fun x => D_comm j i x h.smooth
    have he₂ : (fun x => D j u x * D i u x) = fun x => D i u x * D j u x :=
      funext fun x => mul_comm _ _
    rw [he₁,he₂] at he
    exact he
  · exact h.score_F i j i
  · exact h.score_F i j j
  · exact h.omega_score1 i j hij
  · exact h.omega_score2 i j hij
  · exact h.determinant i j
  · have hc := h.mixed_commutator i j i j 1 hij (Or.inl ⟨rfl,rfl,rfl⟩)
    unfold energy at hc
    linarith only [hc]
  · have hc := h.mixed_commutator i j j i (-1) hij (Or.inr ⟨rfl,rfl,rfl⟩)
    unfold energy at hc
    linarith only [hc]

def planarMoments := (h.fields i j).moments

theorem moment_cone (hij : i ≠ j) (ht : temp u i = 2 - temp u j) :
    (h.planarMoments i j).Cone (temp u j) :=
  Plane.Fields.cone (h.products i j ht) (h.parts i j hij)

theorem plane_from_spectral (hij : i ≠ j) (ht : temp u i = 2 - temp u j) (ha : temp u j ≤ 1)
    (hs : (h.planarMoments i j).Spectral) :
    (h.planarMoments i j).phi (temp u j) + 2*(h.planarMoments i j).prod (temp u j) ≤
      -((h.planarMoments i j).prod (temp u j))^2/128 - ((1-temp u j)/temp u j)^2/128 :=
  Plane.Moments.planar_static (h.moment_cone i j hij ht) (h.temp_pos j) ha hs

end
end Landau.Velocity.Regular
