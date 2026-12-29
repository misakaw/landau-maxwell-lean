module
public import Sharp.TriEntropy28Ratio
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

variable {C : Fin n → TriGauss.Mat} {Y V : Fin n → Point3} {K : ℝ}

/-- At fixed X, compare a component-wise shifted observation against its
original posterior. The shift used on the left depends on i. -/
theorem Proper.row (h : Proper w C) (hK : Capped C V K) (Y : Fin n → Point3)
    (X : Point3) (i : Fin n) (t : ℝ) :
    Real.log (law w C Y X) +
      t*(drift w C Y V X / law w C Y X +
        dot3 (V i) (observedNegativeScore3 w (kernel C Y) (field C Y) X)) -
      t^2*K ≤ Real.log (law w C (translated Y V t) (X+t • V i)) := by
  let R := kernel C Y
  let S := field C Y
  let Y' := translated Y V t
  let A := law w C Y X
  let B := law w C Y' (X+t • V i)
  let a := fun j => R j X
  let b := fun j => kernel C Y' j (X+t • V i)
  have ha : ∀ j, 0 < a j := fun j => normal_pos (h.spd j) _ _
  have hb : ∀ j, 0 < b j := fun j => normal_pos (h.spd j) _ _
  have hp : 0 < A := h.pos Y X
  have hp' : 0 < B := h.pos Y' _
  have hg := log_sum_lower w a b h.wt ha hb hp hp' rfl rfl
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => show
      t*(w j*a j*dot3 (V j) (S j X)) - t*(w j*a j*dot3 (V i) (S j X)) -
        w j*a j*(t^2*K) ≤ w j*a j*(Real.log (b j)-Real.log (a j)) by
    have he : Real.log (b j)-Real.log (a j) =
        t*dot3 (V j) (S j X) - t*dot3 (V i) (S j X) - t^2*halfBill (C j) (V i-V j) :=
      log_shift (h.spd j) (Y j) X (V i) (V j) t
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left (hK i j)
      (mul_nonneg (mul_nonneg (h.wt j) (ha j).le) (sq_nonneg t))])
  have ht := hs.trans hg
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.sum_mul] at ht
  change t*drift w C Y V X - t*(∑ j, w j*R j X * dot3 (V i) (S j X)) -
    A*(t^2*K) ≤ A*(Real.log B-Real.log A) at ht
  rw [scalar_projection w R S X _ hp] at ht
  change Real.log A + t*(drift w C Y V X / A + dot3 (V i) (observedNegativeScore3 w R S X))
    - t^2*K ≤ Real.log B
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub,mul_add,mul_left_comm A t,mul_add A (_ / _),mul_div_cancel₀ _ hp.ne']
  change t*drift w C Y V X - t*(-(A*dot3 (V i) (observedNegativeScore3 w R S X))) -
    A*(t^2*K) ≤ A*(Real.log B-Real.log A) at ht
  linarith only [ht]

def shiftedRows (w : Fin n → ℝ) (C : Fin n → TriGauss.Mat) (Y V : Fin n → Point3)
    (t : ℝ) (X : Point3) :=
  ∑ i, w i * kernel C Y i X * Real.log (law w C (translated Y V t) (X+t • V i))

theorem Proper.minorant (h : Proper w C) (hK : Capped C V K) (Y : Fin n → Point3)
    (X : Point3) (t : ℝ) :
    law w C Y X * Real.log (law w C Y X) +
      t*(drift w C Y V X + firstTerm3 w (kernel C Y) V (field C Y) X) -
      (t^2*K)*law w C Y X ≤ shiftedRows w C Y V t X := by
  let A := law w C Y X
  let p := observedNegativeScore3 w (kernel C Y) (field C Y) X
  have hp : 0 < A := h.pos Y X
  have ha : ∑ i, w i * kernel C Y i X = A := rfl
  have hb : (∑ i, w i * kernel C Y i X * dot3 (V i) p) =
      firstTerm3 w (kernel C Y) V (field C Y) X := rfl
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => show
      w i * kernel C Y i X * (Real.log A+t*(drift w C Y V X/A)-t^2*K) +
        t * (w i * kernel C Y i X * dot3 (V i) p) ≤
      w i * kernel C Y i X * Real.log (law w C (translated Y V t) (X+t • V i)) by
    have hw : 0 ≤ w i * kernel C Y i X := mul_nonneg (h.wt i) (normal_pos (h.spd i) _ _).le
    have hx := mul_le_mul_of_nonneg_left (h.row hK Y X i t) hw
    unfold p A
    linarith only [hx])
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,ha,hb,mul_sub,mul_add,
    mul_left_comm A t,mul_div_cancel₀ _ hp.ne'] at he
  apply le_trans _ he
  unfold A
  exact le_of_eq (by ring)

#print axioms Proper.minorant

end TriEntropy
end
end Landau.Sharp
