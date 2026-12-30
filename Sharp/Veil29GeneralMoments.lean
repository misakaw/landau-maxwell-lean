module
public import Sharp.ScoreMom28
public import Sharp.Veil29Algebra
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
noncomputable section
set_option autoImplicit false

namespace Veil29

theorem mean_gauss_coord_six_any {d : ℕ} (i : Fin d) :
    Mean volume 15 (fun x : Space d => x i ^ 6 * gauss (d := d) 1 x) := by
  have hpoly : GaussTerm (fun x : Space d => x i ^ 5 * gauss (d := d) 1 x) := by
    have h := (((((GaussTerm.normal (d := d) (s := (1:ℝ)) (by norm_num)).coord i).coord i).coord i).coord i).coord i
    convert h using 1
    funext x
    ring
  have h6int : Integrable (fun x : Space d => x i ^ 6 * gauss (d := d) 1 x) := by
    have h := (hpoly.coord i).integrable
    exact h.congr (ae_of_all _ fun x => by ring)
  have hD := hpoly.mean_D i
  have hEq : (fun x : Space d => D i (fun y => y i ^ 5 * gauss (d := d) 1 y) x) =
      fun x => (5 * x i ^ 4 - x i ^ 6) * gauss (d := d) 1 x := by
    funext x
    rw [D_mul i x (by fun_prop) (smooth_gauss 1),
      D_pow i x (f := fun y : Space d => y i) (by fun_prop) 5,
      D_coord, D_gauss]
    simp only [ite_true]
    ring
  have h4raw := ScoreMom28.mean_gauss_four (d := d) i i i i
  have h4val : (if i = i then (1:ℝ) else 0) * (if i = i then 1 else 0) +
      (if i = i then 1 else 0) * (if i = i then 1 else 0) +
      (if i = i then 1 else 0) * (if i = i then 1 else 0) = 3 := by simp; norm_num
  have h4 : Mean volume 3 (fun x : Space d => x i ^ 4 * gauss (d := d) 1 x) := by
    exact (h4raw.change_value h4val).congr fun x => by ring
  have h0 : ∫ x : Space d, (5*x i^4-x i^6)*gauss (d := d) 1 x = 0 := by
    calc
      _ = ∫ x, D i (fun y => y i ^ 5 * gauss (d := d) 1 y) x := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact (congrFun hEq x).symm
      _ = 0 := hD.value
  have hsplit : (∫ x : Space d, (5*x i^4-x i^6)*gauss (d := d) 1 x) =
      5 * (∫ x : Space d, x i^4 * gauss (d := d) 1 x) -
        ∫ x : Space d, x i^6 * gauss (d := d) 1 x := by
    calc
      _ = ∫ x : Space d, 5*(x i^4*gauss (d := d) 1 x)-x i^6*gauss (d := d) 1 x := by
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      _ = _ := by
        rw [integral_sub, integral_const_mul]
        · exact (h4.integrable.const_mul 5)
        · exact h6int
  refine ⟨h6int, ?_⟩
  have hv4 := h4.value
  rw [hsplit, hv4] at h0
  linarith

theorem mean_gauss_scale_envelope_1d :
    Mean volume (423 / 32 : ℝ)
      (fun x : Space 1 => x 0 ^ 2 * envelope (x 0 ^ 2) * gauss (d := 1) 1 x) := by
  have h2raw := Landau.Velocity.mean_gauss_pair (d := 1) (0 : Fin 1) 0
    (by norm_num : (0:ℝ) < 1)
  have h2 : Mean volume 1 (fun x : Space 1 => x 0 ^ 2 * gauss (d := 1) 1 x) := by
    have hv : (if (0:Fin 1) = 0 then (1:ℝ) else 0) = 1 := by simp
    exact (h2raw.change_value hv).congr fun x => by ring
  have h4raw := ScoreMom28.mean_gauss_four (d := 1) (0:Fin 1) 0 0 0
  have hv4 : (if (0:Fin 1) = 0 then (1:ℝ) else 0) * (if (0:Fin 1) = 0 then 1 else 0) +
      (if (0:Fin 1) = 0 then 1 else 0) * (if (0:Fin 1) = 0 then 1 else 0) +
      (if (0:Fin 1) = 0 then 1 else 0) * (if (0:Fin 1) = 0 then 1 else 0) = 3 := by simp; norm_num
  have h4 : Mean volume 3
      (fun x : Space 1 => x 0 ^ 4 * gauss (d := 1) 1 x) := by
    have h := h4raw.change_value hv4
    exact h.congr fun x => by
      ring
  have h6 := mean_gauss_coord_six_any (d := 1) (0:Fin 1)
  have hpoly : ∀ x : Space 1,
      x 0 ^ 2 * envelope (x 0 ^ 2) =
        (41 / 32 : ℝ)*x 0^6-(5:ℝ)*x 0^4+9*x 0^2 := by
    intro x
    unfold envelope
    ring
  have hfun : (fun x : Space 1 => x 0^2*envelope (x 0^2)*gauss (d := 1) 1 x) =
      fun x => ((41 / 32:ℝ)*x 0^6-(5:ℝ)*x 0^4+9*x 0^2)*gauss (d := 1) 1 x := by
    funext x
    rw [hpoly]
  have hi : Integrable (fun x : Space 1 =>
      ((41 / 32:ℝ)*x 0^6-(5:ℝ)*x 0^4+9*x 0^2)*gauss (d := 1) 1 x) := by
    have h := ((h6.integrable.const_mul (41 / 32:ℝ)).sub
      (h4.integrable.const_mul (5:ℝ))).add (h2.integrable.const_mul 9)
    exact h.congr (ae_of_all _ fun x => by
      change (41 / 32:ℝ)*(x 0^6*gauss (d := 1) 1 x)-
        (5:ℝ)*(x 0^4*gauss (d := 1) 1 x)+9*(x 0^2*gauss (d := 1) 1 x)=_
      ring)
  have hval : (∫ x : Space 1,
      ((41 / 32:ℝ)*x 0^6-(5:ℝ)*x 0^4+9*x 0^2)*gauss (d := 1) 1 x)=423 / 32 := by
    calc
      _ = ∫ x : Space 1, (41 / 32:ℝ)*(x 0^6*gauss (d := 1) 1 x)-
          (5:ℝ)*(x 0^4*gauss (d := 1) 1 x)+9*(x 0^2*gauss (d := 1) 1 x) := by
            apply integral_congr_ae
            filter_upwards [] with x
            ring
      _ = (41 / 32:ℝ)*(∫ x : Space 1, x 0^6*gauss (d := 1) 1 x)-
          (5:ℝ)*(∫ x : Space 1, x 0^4*gauss (d := 1) 1 x)+
          9*(∫ x : Space 1, x 0^2*gauss (d := 1) 1 x) := by
            rw [integral_add]
            · rw [integral_sub]
              · rw [integral_const_mul, integral_const_mul, integral_const_mul,
                  h6.value, h4.value, h2.value]
              · exact h6.integrable.const_mul (41 / 32:ℝ)
              · exact h4.integrable.const_mul (5:ℝ)
            · exact ((h6.integrable.const_mul (41 / 32:ℝ)).sub
                (h4.integrable.const_mul (5:ℝ)))
            · exact h2.integrable.const_mul 9
      _ = 423 / 32 := by rw [h6.value,h4.value,h2.value]; norm_num
  have hi' : Integrable (fun x : Space 1 => x 0^2*envelope (x 0^2)*gauss (d := 1) 1 x) :=
    hi.congr (ae_of_all _ fun x => (congrFun hfun x).symm)
  refine ⟨hi', ?_⟩
  calc
    (∫ x : Space 1, x 0^2*envelope (x 0^2)*gauss (d := 1) 1 x) =
      ∫ x : Space 1, ((41 / 32:ℝ)*x 0^6-(5:ℝ)*x 0^4+9*x 0^2)*gauss (d := 1) 1 x := by rw [hfun]
    _ = 423 / 32 := hval

end Veil29
end
end Landau.Sharp
