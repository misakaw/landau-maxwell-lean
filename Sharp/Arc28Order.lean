module
public import Sharp.Arc28Corners
public import Sharp.Transverse28Finite
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix

variable {i j : Fin 2}

/-- The two input coordinates are ordered as axial, then transverse. -/
def axes (hj : i ≠ j) : Point2 ≃ₗ[ℝ] Point2 where
  toFun X := X 0 • e j + X 1 • e i
  invFun Y := ![Y j,Y i]
  left_inv X := by
    funext k
    fin_cases k <;> simp [e,hj,hj.symm]
  right_inv Y := by
    funext k
    fin_cases j <;> fin_cases i <;> fin_cases k <;> simp_all [e]
  map_add' X Y := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' r X := by
    simp only [Pi.smul_apply,smul_eq_mul,smul_add,smul_smul,RingHom.id_apply]

def chart (hj : i ≠ j) : Similarity 2 where
  L := (axes hj).toContinuousLinearEquiv
  offset := 0
  factor := 1
  pos := zero_lt_one
  dot X Y := by
    change vdot (X 0 • e j + X 1 • e i) (Y 0 • e j + Y 1 • e i) = 1*vdot X Y
    fin_cases i <;> fin_cases j <;> simp_all [vdot,Fin.sum_univ_two,e,add_comm]

theorem chart_act (hj : i ≠ j) (X : Point2) : (chart hj).act X = X 0 • e j + X 1 • e i := by
  change X 0 • e j + X 1 • e i + 0 = _
  rw [add_zero]

theorem chart_entry (hj : i ≠ j) (k : Fin 2) :
    (chart hj).entry k 0 = e j k ∧ (chart hj).entry k 1 = e i k := by
  change ((e 0 : Point2) 0 • e j + (e 0 : Point2) 1 • e i) k = _ ∧
    ((e 1 : Point2) 0 • e j + (e 1 : Point2) 1 • e i) k = _
  simp [e]

theorem order_backward (M : Fin 2 → ℝ) {F : Point2 → ℝ} (hf : ContDiff ℝ ∞ F)
    (X : Point2) :
    Landau.Velocity.backward M F X = (∑ a, ∑ b, tensor X a b * D a (D b F) X) +
      (∑ a, M a * D a (D a F) X) - 2 * ∑ a, X a * D a F X := by
  rw [Landau.Velocity.backward_expansion (M:=M) (φ:=F) (v:=X) le_rfl hf]
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem chart_equation (hj : i ≠ j) (M : Fin 2 → ℝ) {F : Point2 → ℝ}
    (hf : ContDiff ℝ ∞ F) :
    Landau.Velocity.backward ![M j,M i] (F ∘ (chart hj).act) = (Landau.Velocity.backward M F) ∘ (chart hj).act := by
  let P := chart hj
  funext X
  change Landau.Velocity.backward ![M j,M i] (F ∘ P.act) X = Landau.Velocity.backward M F (P.act X)
  rw [order_backward _ (hf.comp P.smooth),order_backward _ hf]
  have hh : (∑ a, ∑ b, tensor X a b*D a (D b (F ∘ P.act)) X) =
      ∑ a, ∑ b, tensor (P.act X) a b*D a (D b F) (P.act X) := by
    simpa [Similarity.act,show P.offset = 0 from rfl] using P.hessian X 0 hf
  have hd : (∑ a, X a*D a (F ∘ P.act) X) =
      ∑ a, P.act X a * D a F (P.act X) := by
    simpa [Similarity.act,show P.offset = 0 from rfl] using P.drift X 0 hf
  rw [hh,hd]
  have he : (∑ a, ![M j,M i] a * D a (D a (F ∘ P.act)) X) =
      ∑ a, M a * D a (D a F) (P.act X) := by
    rw [Fin.sum_univ_two,Fin.sum_univ_two,P.DD_act 0 0 X hf,P.DD_act 1 1 X hf]
    have h₀ (k : Fin 2) := (chart_entry hj k).1
    have h₁ (k : Fin 2) := (chart_entry hj k).2
    simp only [P,h₀,h₁,e,ite_mul,zero_mul,one_mul]
    fin_cases i <;> fin_cases j <;> first | exact (hj rfl).elim | simp [add_comm]
  rw [he]

#print axioms chart_equation

end Arc

end
end Landau.Sharp
