module
public import Sharp.ShiftJetBound28
public import Sharp.ShiftRadius28
public import Landau.Similarity
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom

variable {q : ℝ} (n v : Space d)

def move (n v : Space d) (z : ℝ) := n - z • v
def weightK (q : ℝ) (n : Space d) := gauss (q^2) (q • n)

def densityJet (q : ℝ) (n v : Space d) : Jet :=
  let g := weightK q n
  let T := vdot v n
  ⟨g,T*g,(T^2-r2 v)*g⟩

def coordJet (q : ℝ) (n v : Space d) (a b : ℝ) : Jet :=
  (⟨a,b,0⟩ : Jet).product (densityJet q n v)

def speedJet (q : ℝ) (n v : Space d) (i : Fin d) := coordJet q n v (v i) 0
def scoreJet (q : ℝ) (n v : Space d) (i : Fin d) := coordJet q n v (-(n i)) (v i)

theorem move_deriv (i : Fin d) (z : ℝ) :
    HasDerivAt (fun s => move n v s i) (-v i) z := by
  apply (((hasDerivAt_id' z).mul_const (v i)).const_sub (n i)).congr_deriv
  ring

theorem dot_deriv (z : ℝ) :
    HasDerivAt (fun s => vdot v (move n v s)) (-r2 v) z := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (move_deriv n v i z).const_mul (v i))
  apply h.congr_deriv
  rw [r2,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem norm_deriv (z : ℝ) :
    HasDerivAt (fun s => r2 (move n v s)) (-2*vdot v (move n v z)) z := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (move_deriv n v i z).pow 2)
  apply h.congr_deriv
  rw [vdot,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by norm_num; ring

theorem kernel_deriv (hq : 0 < q) (z : ℝ) :
    HasDerivAt (fun s => weightK q (move n v s)) (vdot v (move n v z) *
      weightK q (move n v z)) z := by
  have he (x : Space d) : weightK q x =
      (Real.sqrt (Real.pi * (2*q^2)))⁻¹ ^ d * Real.exp (-(r2 x)/2) := by
    rw [weightK,gauss,r2_smul,show -(q^2*r2 x)/(2*q^2) = -(r2 x)/2 by field_simp]
  simp only [he]
  apply ((((norm_deriv n v z).neg.div_const 2).exp).const_mul _).congr_deriv
  simp only [Pi.neg_apply]
  ring

theorem kernel_regular (hq : 0 < q) :
    Jet.Regular (fun z => densityJet q (move n v z) v) := by
  intro z
  refine ⟨kernel_deriv n v hq z,?_⟩
  apply ((dot_deriv n v z).mul (kernel_deriv n v hq z)).congr_deriv
  dsimp only [densityJet]
  ring

theorem score_regular (hq : 0 < q) (i : Fin d) :
    Jet.Regular (fun z => scoreJet q (move n v z) v i) := by
  have ha : Jet.Regular (fun z => ⟨-(move n v z i),v i,0⟩) := by
    intro z
    exact ⟨(move_deriv n v i z).neg.congr_deriv (by rw [neg_neg]),hasDerivAt_const _ _⟩
  exact ha.product (kernel_regular n v hq)

theorem speed_regular (hq : 0 < q) (i : Fin d) :
    Jet.Regular (fun z => speedJet q (move n v z) v i) := by
  have ha : Jet.Regular (fun _ => ⟨v i,0,0⟩) :=
    fun _ => ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  exact ha.product (kernel_regular n v hq)

#print axioms score_regular
#print axioms speed_regular

end Shift

end
end Landau.Sharp
