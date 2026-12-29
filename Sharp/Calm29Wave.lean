module
public import Sharp.Calm29Residual
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Calm
variable {d : ℕ}

open Rill (β Y W R)
open Arch (cutoff)
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open BeamModel (beta)
variable {t : ℝ}

def band (j t : ℝ) := (series (1-j) 1 t - series (1-j) (-2*j) t)/(1+2*j)
def bandDot (j t : ℝ) := (slope (1-j) 1 t - slope (1-j) (-2*j) t)/(1+2*j)
def fifth (j : ℝ) := (a (1-j) 1 5-a (1-j) (-2*j) 5)/(1+2*j)

theorem far {j u v A B C : ℝ} (hj : 0 < j)
    (hu : |u-A| ≤ C) (hv : |v-B| ≤ 2*j*C) :
    |(u-v)/(1+2*j)-(A-B)/(1+2*j)| ≤ C := by
  have hp : 0 < 1+2*j := by positivity
  rw [← sub_div,show u-v-(A-B)=(u-A)-(v-B) by ring,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (abs_sub _ _).trans ?_
  linarith only [hu,hv]

theorem fifth_le (hd : 4 ≤ d) : |fifth (beta d)| ≤ 1 := by
  have hj := (Rectangle.small hd).1
  have hp : 0 < 1+2*beta d := by positivity
  have hb := b_small hd
  have hy := a_le hb (show |(1:ℝ)| ≤ 1 by simp) 4
  have hw := a_le hb (e_small hd) 4
  rw [abs_of_neg (by linarith : -2*beta d < 0)] at hw
  rw [abs_one] at hy
  rw [fifth,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  exact (abs_sub _ _).trans (add_le_add hy (hw.trans (by linarith)))

theorem wave_approx (hd : 4 ≤ d) (ht : t ∈ Icc (0:ℝ) (1/9)) :
    |R d t-band (beta d) t| ≤ 9/7*t^6 ∧
    |β d t*(R d t+W d t)-bandDot (beta d) t| ≤ 7*t^5 := by
  have hj := (Rectangle.small hd).1
  have hy := remainder (f:=Y d) hd (show |(1:ℝ)| ≤ 1 by simp) ht
    (by simp [Y,Arch.rewind,cutoff]) (fun u hu => by rw [one_mul]; exact Rill.dY hd hu)
  have hw := remainder (f:=W d) hd (e_small hd) ht
    (by simp [W,Arch.rewind,cutoff]) (fun u hu => Rill.dW hd hu)
  simp only [one_mul,mul_one,abs_one] at hy
  rw [abs_of_neg (by linarith : -2*beta d < 0)] at hw
  have he : β d t*(R d t+W d t) =
      (β d t*Y d t-(-2*beta d*β d t*W d t))/(1+2*beta d) := by
    unfold R
    field_simp
    ring
  rw [he]
  exact ⟨far hj hy.1 (hw.1.trans_eq (by ring)),far hj hy.2 (hw.2.trans_eq (by ring))⟩

#print axioms wave_approx

end Calm
end
end Landau.Sharp
