module
public import Sharp.Calm29Series
public import Sharp.Calm29Control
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
variable {t u e : ℝ}

theorem b_small (hd : 4 ≤ d) : |1-beta d| ≤ 1 := by
  obtain ⟨hl,hu⟩ := Rectangle.small hd
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem e_small (hd : 4 ≤ d) : |-2*beta d| ≤ 1 := by
  obtain ⟨hl,hu⟩ := Rectangle.small hd
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem cut_low (hd : 4 ≤ d) (ht : t ∈ Icc (0:ℝ) (1/9)) :
    8/9 ≤ cutoff d t := by
  unfold cutoff
  linarith only [ht.2,mul_nonneg (Rectangle.small hd).1.le ht.1]

theorem cut_pos (hd : 4 ≤ d) (ht : t ∈ Icc (0:ℝ) (1/9)) :
    0 < cutoff d t := lt_of_lt_of_le (by norm_num) (cut_low hd ht)

/-- The residual bound is obtained on the full interval, with no
hypothesis about the size of the error quotient near zero. -/
theorem remainder (hd : 4 ≤ d) (he : |e| ≤ 1) (ht : t ∈ Icc (0:ℝ) (1/9))
    {f : ℝ → ℝ} (hf : f 0 = 1)
    (h : ∀ u, 0 < cutoff d u → HasDerivAt f (e*β d u*f u) u) :
    |f t-series (1-beta d) e t| ≤ 9/7*|e| *t^6 ∧
    |e*β d t*f t-slope (1-beta d) e t| ≤ 7*|e| *t^5 := by
  let b := 1-beta d
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 (1/9) := Icc_subset_Icc_right ht.2
  refine control (f:=fun u => f u-series b e u) (g:=fun u => e*β d u*f u-slope b e u)
    ht.1 ht.2 (abs_nonneg _) (by simp [series,hf]) (fun u hu =>
      (h u (cut_pos hd (hsub hu))).sub (dseries b e u)) ?_
  intro u hu
  have hc := cut_pos hd (hsub hu)
  have hh : cutoff d u*(e*β d u*f u-slope b e u) =
      e*(f u-series b e u)-((1-b*u)*slope b e u-e*series b e u) := by
    calc
      _ = e*(cutoff d u*β d u)*f u-cutoff d u*slope b e u := by ring
      _ = _ := by rw [Rill.cancel hc]; unfold cutoff; dsimp [b]; ring
  have hm : |e*(f u-series b e u)| ≤ |f u-series b e u| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (by positivity) he
  calc
    _ ≤ cutoff d u*|e*β d u*f u-slope b e u| :=
      mul_le_mul_of_nonneg_right (cut_low hd (hsub hu)) (abs_nonneg _)
    _ = |cutoff d u*(e*β d u*f u-slope b e u)| := by rw [abs_mul,abs_of_pos hc]
    _ ≤ _ := by
      rw [hh]
      exact (abs_sub _ _).trans (add_le_add hm (drift (b_small hd) he hu.1))

#print axioms remainder

end Calm
end
end Landau.Sharp
