module
public import Sharp.Roll29Simple
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Roll
variable {d : ℕ}

open Flex (Mat)
open scoped Matrix
variable {A B Q : Mat d} {Y u z : Space d} {i j k : Fin d} {s t : ℝ}
open Matrix (vecMulVec)

def blade (u z : Space d) := vecMulVec u z - vecMulVec z u

theorem blade_sq (hu : u ⬝ᵥ u = 1) (hz : z ⬝ᵥ z = 1) (h : u ⬝ᵥ z = 0) :
    blade u z * blade u z = -(vecMulVec u u + vecMulVec z z) := by
  have ht : z ⬝ᵥ u = 0 := by rw [dotProduct_comm,h]
  simp only [blade,sub_mul,mul_sub,Matrix.vecMulVec_mul_vecMulVec,hu,hz,h,ht,
    zero_smul,one_smul]
  simp only [Matrix.vecMulVec_zero]
  abel

theorem simple_blade (hu : u ⬝ᵥ u = 1) (hz : z ⬝ᵥ z = 1) (h : u ⬝ᵥ z = 0) :
    Simple (blade u z) := by
  constructor
  · rw [blade,Matrix.transpose_sub,Matrix.transpose_vecMulVec,
      Matrix.transpose_vecMulVec,neg_sub]
  rw [blade_sq hu hz h,neg_mul]
  have ht : z ⬝ᵥ u = 0 := by rw [dotProduct_comm,h]
  simp [blade,add_mul,mul_sub,Matrix.vecMulVec_mul_vecMulVec,hu,hz,h,ht]

theorem basis_dot (i : Fin d) (u : Space d) : e i ⬝ᵥ u = u i := by
  simp [dotProduct,e]

theorem axis_blade (k : Fin d) (hu : u ⬝ᵥ u = 1) (hk : u k = 0) :
    Simple (blade (e k) u) :=
  simple_blade (by rw [basis_dot]; simp [e]) hu ((basis_dot k u).trans hk)

theorem simple_zero : Simple (0 : Mat d) := by constructor <;> simp

/-- Uniform sampling of an ordered pair of coordinates. A pair meeting
the distinguished axis or the diagonal is assigned the identity turn. -/
def cold (k i j : Fin d) : Mat d :=
  if i=k ∨ j=k then 0 else blade (e j) (e i)

theorem cold_simple (k i j : Fin d) : Simple (cold k i j) := by
  unfold cold
  split
  · exact simple_zero
  by_cases h : i=j
  · rw [h,blade,sub_self]
    exact simple_zero
  exact axis_blade _ (by rw [basis_dot]; simp [e]) (by simp [e,h])

theorem cold_skew (k i j : Fin d) : cold k j i = -cold k i j := by
  by_cases hi : i=k <;> by_cases hj : j=k <;> simp [cold,hi,hj,blade]

#print axioms cold_simple
#print axioms axis_blade

end Roll
end
end Landau.Sharp
