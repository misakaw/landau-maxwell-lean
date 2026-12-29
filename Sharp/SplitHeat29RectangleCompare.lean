module
public import Sharp.SplitHeat29LineWeak
public import Sharp.SplitHeat29LineDesign
public import Sharp.SplitHeat29LineInformation
public import Sharp.Pack29Certificate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Rectangle
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.Axial
variable {T x y z j u U w P B K D M R₀ : ℝ}

theorem positive (ht : 0 < t) : 0 < scale t := by
  unfold scale
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

theorem remaining (t : ℝ) : 0 < 1-scale t := by
  rw [scale,sub_sub_cancel]
  exact Real.exp_pos _

theorem increases (h : s ≤ t) : scale s ≤ scale t := by
  unfold scale
  exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) _

theorem small (hd : 4 ≤ d) : beta d ∈ Ioc (0:ℝ) (1/3) := by
  refine ⟨j_pos (by omega),one_div_le_one_div_of_le (by norm_num) ?_⟩
  have h : (4:ℝ) ≤ d := by exact_mod_cast hd
  unfold order
  linarith

theorem speed (hd : 2 ≤ d) : relaxationRate d = 4*(1+beta d) := by
  have h := order_pos hd
  unfold relaxationRate beta
  field_simp
  unfold order
  ring

theorem compare {f g f' g' : ℝ → ℝ} (ht : 0 < t) (r : ℝ) (h : f 0 ≤ g 0)
    (hf : ∀ s, HasDerivAt f (f' s) s) (hg : ∀ s, HasDerivAt g (g' s) s)
    (hs : ∀ s ∈ Ioo 0 t, f' s+r*f s ≤ g' s+r*g s) : f t ≤ g t := by
  let F := fun s => Real.exp (r*s)*(g s-f s)
  let G := fun s => Real.exp (r*s)*(g' s+r*g s-(f' s+r*f s))
  have hd (s : ℝ) : HasDerivAt F (G s) s := by
    apply ((((hasDerivAt_id' s).const_mul r).exp).mul ((hg s).sub (hf s))).congr_deriv
    dsimp [G]
    ring
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  obtain ⟨s,hs',he⟩ := exists_hasDerivAt_eq_slope F G ht hc.continuousOn (fun s _ => hd s)
  have hp : 0 ≤ G s := mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hs s hs'))
  rw [he,sub_zero] at hp
  have hh : 0 ≤ F t := le_trans (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h))
    (sub_nonneg.mp (by simpa using (le_div_iff₀ ht).mp hp))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (Real.exp_pos _))

#print axioms compare

end Rectangle

end SplitHeat
end Dual
end
end Landau.Sharp
