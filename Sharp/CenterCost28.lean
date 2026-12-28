module
public import Sharp.CenterFisher28
public import Sharp.CenterWidths28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Center

open Landau.Dynamics Landau.Velocity.Atom

open Chord

def row (d : ℕ) (t x : ℝ) :=
  (1+x*thermalFactor d t)/(scale t*(1+x*ratio d t))

theorem row_eq (ht : 0 < t) (μ : Measure (Space d)) (i : Fin d) :
    axisCost μ t i = row d t (offset μ i) := by
  have hs := (scale_range ht).1.ne'
  rw [axisCost,prescribed,row,ratio,meanWidth,offset]
  rw [mul_comm (thermalFactor _ _)]
  congr 1
  field_simp

variable [NeZero d]

theorem offset_eq (hd : 2 ≤ d) (hb : b ∈ Icc (0:ℝ) 1) (i : Fin d) :
    offset (Peak.reference (point d b)) i =
      if i = 0 then -(1-b) else (1-b)/order d := by
  have hq := (order_pos hd).ne'
  rw [offset,diffusivity,Peak.ref_temp (valid hb),temp hb,theta]
  unfold order at hq ⊢
  split <;> field_simp <;> ring

theorem cost (hd : 2 ≤ d) (hb : b ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    ∑ i, axisCost (Peak.reference (point d b)) t i =
      row d t (-(1-b)) + order d*row d t ((1-b)/order d) := by
  let H := row d t (-(1-b))
  let V := row d t ((1-b)/order d)
  have h (i : Fin d) : axisCost (Peak.reference (point d b)) t i =
      V + if i = 0 then H-V else 0 := by
    rw [row_eq ht,offset_eq hd hb]
    split <;> simp [V,H]
  simp only [h,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  dsimp only [V,H,order]
  ring

#print axioms cost

end Center

end
end Landau.Sharp
