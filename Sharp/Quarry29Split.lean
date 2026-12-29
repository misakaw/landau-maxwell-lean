module
public import Sharp.Quarry29Trace
public import Sharp.SingleAxis29Parts
public import Sharp.Keel29Sum
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Quarry
variable {d : ℕ}

open Landau.Velocity
open SingleAxis (join join_hot join_cold block block_hh block_hc block_ch block_cc)
open Matrix (vecMulVec trace)
open scoped Matrix BigOperators
variable {q : ℕ}

theorem split_trace (o : Fin (q+1)) (Y : Mat (q+1)) (a : ℝ) (b c : Vec q) (D : Mat q)
    (hh : Y o o = a) (hc : ∀ i, Y o (o.succAbove i) = b i)
    (ch : ∀ i, Y (o.succAbove i) o = c i)
    (cc : ∀ i j, Y (o.succAbove i) (o.succAbove j) = D i j) :
    trace (Y*Y) = a^2+2*(b ⬝ᵥ c)+trace (D*D) := by
  rw [Matrix.trace,Fin.sum_univ_succAbove _ o]
  simp only [Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_succAbove _ o,hh,hc,ch,cc,
    Finset.sum_add_distrib]
  change a*a + b ⬝ᵥ c + (c ⬝ᵥ b + trace (D*D)) = _
  rw [dotProduct_comm c b]
  ring

def arr (A : Mat q) : Fin q → Fin q → ℝ := fun i j => A i j

theorem arr_at (A : Mat q) (i j : Fin q) : arr A i j = A i j := rfl

theorem block_trace (o : Fin (q+1)) (k g : ℝ) (v w : Vec q) (A T : Mat q)
    (ha : Aᵀ = A) (ht : Tᵀ = T) :
    let R := block o g w (arr T)
    let K := block o k v (arr A)
    trace (R*K*R*K) = total k g v w A T := by
  dsimp only
  rw [Matrix.mul_assoc _ (block o g w (arr T)),← expand k g v w A T ht]
  apply split_trace o
  · rw [Matrix.mul_apply,Fin.sum_univ_succAbove _ o]
    simp only [block_hh,block_hc,block_ch,dotProduct]
  · intro i
    rw [Matrix.mul_apply,Fin.sum_univ_succAbove _ o]
    simp only [block_hh,block_hc,block_cc,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    change g*v i+(w ᵥ* A) i = _
    rw [← Matrix.mulVec_transpose,ha]
  · intro i
    rw [Matrix.mul_apply,Fin.sum_univ_succAbove _ o]
    simp only [block_ch,block_cc,block_hh,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [mul_comm (w i) k]
    rfl
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_succAbove _ o]
  simp only [block_ch,block_cc,block_hc,arr_at,Matrix.add_apply,Matrix.vecMulVec_apply,Matrix.mul_apply]

theorem block_sq (o : Fin (q+1)) (k : ℝ) (v : Vec q) (A : Mat q) (z : ℝ) (x : Vec q) :
    Keel.sq (block o k v (arr A)) (join o z x) =
      k*z*z+2*z*(v ⬝ᵥ x)+x ⬝ᵥ A *ᵥ x := by
  change join o z x ⬝ᵥ (block o k v (arr A) *ᵥ join o z x) = _
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succAbove _ o,join_hot,join_cold,
    block_hh,block_hc,block_ch,block_cc,arr_at,mul_add,Finset.sum_add_distrib]
  have e : ∑ i, x i*(v i*z) = z*∑ i, v i*x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  ring

#print axioms block_trace
#print axioms block_sq

end Quarry
end
end Landau.Sharp
