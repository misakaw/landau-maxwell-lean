module
public import Sharp.ChordVariance
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

def diagonalForm (m p : Space d) := ∑ i, m i * (p i)^2

def turnScale (h : ℝ) := 1-2*h+4*h^2
def modeScale (d : ℕ) (h : ℝ) := 1-(4+2/order d)*h+4*h^2

theorem diag_const (a : ℝ) (p : Space d) :
    diagonalForm (fun _ => a) p = a*r2 p := by simp [diagonalForm,r2,Finset.mul_sum]

theorem diag_e (m : Space d) (i : Fin d) : diagonalForm m (e i) = m i := by
  simp [diagonalForm,e,ite_pow]

variable [NeZero d]

theorem input_mean (M : Space d) (h : ℝ) (p : Space d) :
    uniform (fun a => input M h a p) = 2*h*diagonalForm M p := by
  rw [uniform_pair]
  have hs (a : Channel d) : (input M h (a,true) p+input M h (a,false) p)/2 =
      input M h (a,true) p := by
    change (input M h (a,true) p+input M h (a,true) p)/2 = _
    ring
  simp_rw [hs]
  rw [uniform,channels]
  change (count d)⁻¹ * _ = _
  simp only [input,Finset.sum_const_zero,add_zero,diagonalForm]
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := count_pos d
  field_simp

theorem dual_square (hd : 2 ≤ d) (hh : 0 ≤ h) (p : Space d) (i : Fin d) :
    uniform (fun a => (dual h a p i)^2) =
      modeScale d h * (p i)^2 + 2*h/order d * r2 p := by
  let F := fun c : Channel d =>
    match c with
    | .inl _ => (0:ℝ)
    | .inr (k,l) => (spinVec k l p i)^2
  have he (a : Channel d) :
      ((dual h (a,true) p i)^2+(dual h (a,false) p i)^2)/2 =
        (1-2*h)^2*(p i)^2 + h*(count d/order d)*F a := by
    rcases a with k|⟨k,l⟩
    · simp only [dual,turn,Pi.smul_apply,smul_eq_mul,F]
      ring
    have ha : spinCoeff d h false = -spinCoeff d h true := by simp [spinCoeff]
    simp only [dual,turn,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Bool.not_true,
      Bool.not_false,F,ha]
    linear_combination (spinVec k l p i)^2 * spinCoeff_square hd hh true
  rw [uniform_pair]
  simp_rw [he]
  rw [uniform_add,uniform_const,uniform_mul]
  have hm : uniform F = (count d)⁻¹ * (2*(r2 p - p i*p i)) := by
    rw [uniform,channels]
    simp only [F,Finset.sum_const_zero,zero_add,pow_two,spin_product,ite_true]
    rfl
  rw [hm,modeScale]
  have := count_pos d
  have := order_pos hd
  field_simp
  ring

theorem dual_diag (hd : 2 ≤ d) (hh : 0 ≤ h) (m p : Space d) :
    uniform (fun a => diagonalForm m (dual h a p)) =
      modeScale d h * diagonalForm m p + (2*h/order d)*(∑ i, m i)*r2 p := by
  let A : Avg (Event d) := Avg.all
  change A (fun a => diagonalForm m (dual h a p)) = _
  unfold diagonalForm
  rw [A.sum Finset.univ (fun i a => m i * (dual h a p i)^2)]
  simp_rw [A.mul]
  change (∑ i, m i * uniform (fun a => (dual h a p i)^2)) = _
  simp_rw [dual_square hd hh p,mul_add,Finset.sum_add_distrib]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

theorem dual_norm (hd : 2 ≤ d) (hh : 0 ≤ h) (p : Space d) :
    uniform (fun a => r2 (dual h a p)) = turnScale h * r2 p := by
  have he := dual_diag hd hh (fun _ => 1) p
  simp only [diag_const,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at he
  rw [he,turnScale,modeScale]
  have := order_pos hd
  field_simp
  unfold order
  ring

#print axioms dual_diag
#print axioms dual_norm

end Chord

end
end Landau.Sharp
