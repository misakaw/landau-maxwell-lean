module
public import Sharp.Pivot28Total
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Prompt.Pivot
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

variable {A B : ℝ}

theorem start (hn : Standard μ₀) (k : Fin 3) (κ A B T : ℝ) :
    (gauge (diffusivity μ₀ k) κ).start (evolve (axis k A B) T 0) μ₀ k ≤
      bill k (diffusivity μ₀ k) κ A B T 0 := by
  obtain ⟨i,j,hi,hj,he⟩ := Early.pair k
  have h₀ := hn.trace
  rw [Early.triple hi hj he] at h₀
  have hδ : Velocity.diagonal μ₀ i+Velocity.diagonal μ₀ j = 2*diffusivity μ₀ k := by
    norm_num [diffusivity,order]
    norm_num at h₀
    linarith only [h₀]
  have h₁ : total k (diffusivity μ₀ k) A B T 0 = 0 := by simp [total,basis_zero,fee_zero]
  have h₂ := evolve_eq hi hj A B T 0
  rw [Gauge.start,bill,h₁,zero_add,Early.triple hi hj he,Early.triple hi hj he]
  simp only [gauge,axis,ite_eq_right hi,ite_eq_right hj,← h₂]
  norm_num [addH,addC,bh,bc,y,Axial.timeX]
  exact le_of_eq (by linear_combination evolve (axis k A B) T 0 i * κ^2 * hδ)

def topH (x δ κ : ℝ) := PH x δ + addH x δ κ
def topC (x δ κ : ℝ) := PC x δ + addC x δ κ

theorem terminal (μ₀ : Measure (Space 3)) (k : Fin 3) (κ A B T : ℝ) :
    let x := Axial.timeX T
    let δ := diffusivity μ₀ k
    bill k δ κ A B T T = Delta.allowance μ₀ k T x (heat x δ) κ (axis k A B)
      (invoice μ₀ k T κ (topH x δ κ) (topC x δ κ)) := by
  dsimp only
  rw [bill,total_end,evolve_top,axis_pay,Delta.allowance]
  simp only [invoice,sub_add_cancel]
  rw [axis_pay,topH,topC]
  ring

#print axioms start
#print axioms terminal

end Prompt.Pivot

end Dual

end
end Landau.Sharp
