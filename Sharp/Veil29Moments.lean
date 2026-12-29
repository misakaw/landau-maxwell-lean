module
public import Sharp.ScoreMom28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
noncomputable section
set_option autoImplicit false

namespace Veil29

/-- The sixth coordinate moment of the normalized standard Gaussian. -/
theorem mean_gauss_coord_six (i : Fin 3) :
    Mean volume 15 (fun x : Space 3 => x i ^ 6 * gauss (d := 3) 1 x) := by
  have hpoly : GaussTerm (fun x : Space 3 => x i ^ 5 * gauss (d := 3) 1 x) := by
    have h := (((((GaussTerm.normal (d := 3) (s := (1:ℝ)) (by norm_num)).coord i).coord i).coord i).coord i).coord i
    convert h using 1
    funext x
    ring
  have h6int : Integrable (fun x : Space 3 => x i ^ 6 * gauss (d := 3) 1 x) := by
    have h := (hpoly.coord i).integrable
    exact h.congr (ae_of_all _ fun x => by ring)
  have hD := hpoly.mean_D i
  have hEq : (fun x : Space 3 => D i (fun y => y i ^ 5 * gauss (d := 3) 1 y) x) =
      fun x => (5 * x i ^ 4 - x i ^ 6) * gauss (d := 3) 1 x := by
    funext x
    rw [D_mul i x (by fun_prop) (smooth_gauss 1),
      D_pow i x (f := fun y : Space 3 => y i) (by fun_prop) 5,
      D_coord, D_gauss]
    simp only [ite_true]
    ring
  have h4 := ScoreMom28.mean_gauss_four (d := 3) i i i i
  have hv4 : (if i = i then (1:ℝ) else 0) * (if i = i then 1 else 0) +
      (if i = i then 1 else 0) * (if i = i then 1 else 0) +
      (if i = i then 1 else 0) * (if i = i then 1 else 0) = 3 := by simp; norm_num
  have h4' : Mean volume 3
      (fun x : Space 3 => x i ^ 4 * gauss (d := 3) 1 x) := by
    have h := h4.change_value hv4
    exact h.congr fun x => by ring
  have h0 : ∫ x : Space 3,
      (5 * x i ^ 4 - x i ^ 6) * gauss (d := 3) 1 x = 0 := by
    calc
      _ = ∫ x, D i (fun y => y i ^ 5 * gauss (d := 3) 1 y) x := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact (congrFun hEq x).symm
      _ = 0 := hD.value
  refine ⟨h6int, ?_⟩
  have hv6 := h4'.value
  have hsplit : (∫ x : Space 3, (5*x i^4 - x i^6) * gauss (d := 3) 1 x) =
      5 * (∫ x : Space 3, x i^4 * gauss (d := 3) 1 x) -
        ∫ x : Space 3, x i^6 * gauss (d := 3) 1 x := by
    calc
      _ = ∫ x : Space 3, 5 * (x i ^ 4 * gauss (d := 3) 1 x) -
          x i ^ 6 * gauss (d := 3) 1 x := by
            apply integral_congr_ae
            filter_upwards [] with x
            ring
      _ = _ := by rw [integral_sub, integral_const_mul]; exact (h4'.integrable.const_mul 5); exact h6int
  rw [hsplit, hv6] at h0
  linarith

end Veil29
end
end Landau.Sharp
