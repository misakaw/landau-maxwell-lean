module
public import Sharp.Flex29Pullback
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Matrix Filter Topology
open scoped Matrix MatrixOrder ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Flex
variable {d : ℕ}

theorem mean_score_test {P : Mat d} (hP : P.PosDef) (Y : Space d)
    (f : Space d → ℝ) (hf : Continuous f) (a : ℝ)
    (hstd : Mean volume a (fun z : Space d => f ((CFC.sqrt P)⁻¹ *ᵥ z) *
      gauss (d := d) 1 z)) :
    Mean volume a (fun X : Space d => f (score P Y X) * normal P Y X) := by
  let S : Mat d := CFC.sqrt P
  let L : Mat d := S⁻¹
  let f0 : Space d → ℝ := fun X => f (score P 0 X)
  have hf0 : Continuous f0 := by
    dsimp [f0, score]
    fun_prop
  have hscore0 (z : Space d) : score P 0 (S *ᵥ z) = L *ᵥ z := by
    simpa [S, L, score] using covarianceSqrt_inverse_mul hP z
  have hstd0 : Mean volume a
      (fun z : Space d => f0 (S *ᵥ z) * gauss (d := d) 1 z) := by
    have hfEq : (fun z : Space d => f0 (S *ᵥ z) * gauss (d := d) 1 z) =
        (fun z : Space d => f (L *ᵥ z) * gauss (d := d) 1 z) := by
      funext z
      simp [f0, hscore0]
    exact hstd.congr (fun z => (congrFun hfEq z).symm)
  have hcenterInt : Integrable (fun X : Space d => f0 X * normal P 0 X) := by
    apply (normal_weighted_integrable_iff hP f0 hf0).mpr
    simpa [S, L] using hstd0.integrable
  have hcenter : Mean volume a (fun X : Space d => f0 X * normal P 0 X) := by
    refine ⟨hcenterInt, ?_⟩
    calc
      (∫ X : Space d, f0 X * normal P 0 X) =
          ∫ z : Space d, f0 (S *ᵥ z) * gauss (d := d) 1 z := by
        simpa [S] using normal_weighted_integral_change hP f0 hf0
      _ = a := hstd0.value
  let gY : Space d → ℝ := fun X => f (score P Y X) * normal P Y X
  let g0 : Space d → ℝ := fun X => f0 X * normal P 0 X
  have hshift (x : Space d) : gY (x + Y) = g0 x := by
    simp [gY, g0, f0, score, normal]
  have hchange : gY = fun x => g0 (x - Y) := by
    funext x
    have h := hshift (x - Y)
    simpa using h
  have hcomp : Integrable (fun x : Space d => g0 (x + -Y)) :=
    (measurePreserving_add_right volume (-Y)).integrable_comp_of_integrable hcenter.integrable
  have hgy : Integrable gY := by
    have he : (fun x : Space d => g0 (x + -Y)) = gY := by
      simpa [sub_eq_add_neg] using hchange.symm
    simpa only [he] using hcomp
  refine ⟨hgy, ?_⟩
  calc
    (∫ x : Space d, gY x) = ∫ x : Space d, g0 (x - Y) := by rw [hchange]
    _ = ∫ x : Space d, g0 x := integral_sub_right_eq_self g0 Y
    _ = a := hcenter.value

theorem linear_score_coord (L : Mat d) (hL : L.IsSymm) (i : Fin d) (z : Space d) :
    linear (L *ᵥ e i) z = (L *ᵥ z) i := by
  calc
    linear (L *ᵥ e i) z = vdot (L *ᵥ e i) z := rfl
    _ = vdot z (L *ᵥ e i) := by
      change (L *ᵥ e i) ⬝ᵥ z = z ⬝ᵥ (L *ᵥ e i)
      exact dotProduct_comm _ _
    _ = vdot (e i) (L *ᵥ z) := hL.dotProduct_mulVec_comm.symm
    _ = (L *ᵥ z) i := by simp [vdot, e]

theorem score_coeff_dot {P : Mat d} (hP : P.PosDef) (i j : Fin d) :
    linear ((CFC.sqrt P)⁻¹ *ᵥ e i) ((CFC.sqrt P)⁻¹ *ᵥ e j) = (P⁻¹) i j := by
  let S : Mat d := CFC.sqrt P
  let L : Mat d := S⁻¹
  have hdata := covarianceSqrt_data P hP
  have hsq : S * S = P := by simpa [S, pow_two] using hdata.1
  have hSsym : S.IsSymm := by simpa [S] using hdata.2.1.isSymm
  have hLsym : L.IsSymm := by
    dsimp [L]
    exact hSsym.inv
  have hLsq : L * L = P⁻¹ := by
    dsimp [L]
    rw [← hsq, Matrix.mul_inv_rev]
  calc
    linear (L *ᵥ e i) (L *ᵥ e j) = vdot (L *ᵥ e i) (L *ᵥ e j) := rfl
    _ = vdot (e i) (L *ᵥ (L *ᵥ e j)) := by
      change (L *ᵥ e i) ⬝ᵥ (L *ᵥ e j) = (e i) ⬝ᵥ L *ᵥ (L *ᵥ e j)
      calc
        (L *ᵥ e i) ⬝ᵥ (L *ᵥ e j) = (L *ᵥ e j) ⬝ᵥ (L *ᵥ e i) := dotProduct_comm _ _
        _ = (e i) ⬝ᵥ L *ᵥ (L *ᵥ e j) :=
          (hLsym.dotProduct_mulVec_comm (x := e i) (y := L *ᵥ e j)).symm
    _ = vdot (e i) (P⁻¹ *ᵥ e j) := by rw [Matrix.mulVec_mulVec, hLsq]
    _ = (P⁻¹) i j := by simp [vdot, e, Matrix.mulVec, dotProduct]

theorem score_mean_one {P : Mat d} (hP : P.PosDef) (Y : Space d) (i : Fin d) :
    Mean volume 0 (fun X : Space d => score P Y X i * normal P Y X) := by
  let S : Mat d := CFC.sqrt P
  let L : Mat d := S⁻¹
  have hdata := covarianceSqrt_data P hP
  have hSsym : S.IsSymm := by simpa [S] using hdata.2.1.isSymm
  have hLsym : L.IsSymm := by
    dsimp [L]
    exact hSsym.inv
  have hs := mean_linear_one (L *ᵥ e i)
  have hstd : Mean volume 0
      (fun z : Space d => (L *ᵥ z) i * gauss (d := d) 1 z) :=
    hs.congr (fun z => by rw [linear_score_coord L hLsym i z])
  have hf : Continuous (fun s : Space d => s i) := continuous_apply i
  have hstd' : Mean volume 0
      (fun z : Space d => (((CFC.sqrt P)⁻¹ *ᵥ z) i) * gauss (d := d) 1 z) := by
    simpa [S, L] using hstd
  simpa [score] using mean_score_test hP Y (fun s => s i) hf 0 hstd'

theorem score_mean_two {P : Mat d} (hP : P.PosDef) (Y : Space d)
    (i j : Fin d) :
    Mean volume (P⁻¹ i j)
      (fun X : Space d => score P Y X i * score P Y X j * normal P Y X) := by
  let S : Mat d := CFC.sqrt P
  let L : Mat d := S⁻¹
  have hdata := covarianceSqrt_data P hP
  have hSsym : S.IsSymm := by simpa [S] using hdata.2.1.isSymm
  have hLsym : L.IsSymm := by
    dsimp [L]
    exact hSsym.inv
  have hs := mean_linear_two (L *ᵥ e i) (L *ᵥ e j)
  have hval : linear (L *ᵥ e i) (L *ᵥ e j) = P⁻¹ i j := by
    simpa [S, L] using score_coeff_dot hP i j
  have hstd : Mean volume (P⁻¹ i j)
      (fun z : Space d => (L *ᵥ z) i * (L *ᵥ z) j * gauss (d := d) 1 z) := by
    have hv := hs.change_value hval
    exact hv.congr (fun z => by rw [linear_score_coord L hLsym i z,
      linear_score_coord L hLsym j z])
  have hf : Continuous (fun s : Space d => s i * s j) := (continuous_apply i).mul (continuous_apply j)
  have hstd' : Mean volume (P⁻¹ i j)
      (fun z : Space d => ((CFC.sqrt P)⁻¹ *ᵥ z) i * ((CFC.sqrt P)⁻¹ *ᵥ z) j *
        gauss (d := d) 1 z) := by
    simpa [S, L] using hstd
  simpa [score] using mean_score_test hP Y (fun s => s i * s j) hf (P⁻¹ i j) hstd'

theorem score_mean_three {P : Mat d} (hP : P.PosDef) (Y : Space d)
    (i j k : Fin d) :
    Mean volume 0
      (fun X : Space d => score P Y X i * score P Y X j * score P Y X k * normal P Y X) := by
  let S : Mat d := CFC.sqrt P
  let L : Mat d := S⁻¹
  have hdata := covarianceSqrt_data P hP
  have hSsym : S.IsSymm := by simpa [S] using hdata.2.1.isSymm
  have hLsym : L.IsSymm := by
    dsimp [L]
    exact hSsym.inv
  have hs := mean_linear_three (L *ᵥ e i) (L *ᵥ e j) (L *ᵥ e k)
  have hstd : Mean volume 0
      (fun z : Space d => (L *ᵥ z) i * (L *ᵥ z) j * (L *ᵥ z) k *
        gauss (d := d) 1 z) := by
    exact hs.congr (fun z => by
      rw [linear_score_coord L hLsym i z, linear_score_coord L hLsym j z,
        linear_score_coord L hLsym k z])
  have hf : Continuous (fun s : Space d => s i * s j * s k) := by fun_prop
  have hstd' : Mean volume 0
      (fun z : Space d => ((CFC.sqrt P)⁻¹ *ᵥ z) i * ((CFC.sqrt P)⁻¹ *ᵥ z) j *
        ((CFC.sqrt P)⁻¹ *ᵥ z) k * gauss (d := d) 1 z) := by
    simpa [S, L] using hstd
  simpa [score] using mean_score_test hP Y (fun s => s i * s j * s k) hf 0 hstd'

theorem score_mean_four {P : Mat d} (hP : P.PosDef) (Y : Space d)
    (i j k l : Fin d) :
    Mean volume
      ((P⁻¹ i j) * (P⁻¹ k l) + (P⁻¹ i k) * (P⁻¹ j l) + (P⁻¹ i l) * (P⁻¹ j k))
      (fun X : Space d => score P Y X i * score P Y X j * score P Y X k *
        score P Y X l * normal P Y X) := by
  let S : Mat d := CFC.sqrt P
  let L : Mat d := S⁻¹
  have hdata := covarianceSqrt_data P hP
  have hSsym : S.IsSymm := by simpa [S] using hdata.2.1.isSymm
  have hLsym : L.IsSymm := by
    dsimp [L]
    exact hSsym.inv
  have hs := mean_linear_four (L *ᵥ e i) (L *ᵥ e j) (L *ᵥ e k) (L *ᵥ e l)
  have hval :
      linear (L *ᵥ e i) (L *ᵥ e j) * linear (L *ᵥ e k) (L *ᵥ e l) +
      linear (L *ᵥ e i) (L *ᵥ e k) * linear (L *ᵥ e j) (L *ᵥ e l) +
      linear (L *ᵥ e i) (L *ᵥ e l) * linear (L *ᵥ e j) (L *ᵥ e k) =
      (P⁻¹ i j) * (P⁻¹ k l) + (P⁻¹ i k) * (P⁻¹ j l) + (P⁻¹ i l) * (P⁻¹ j k) := by
    rw [show linear (L *ᵥ e i) (L *ᵥ e j) = P⁻¹ i j by
      simpa [S, L] using score_coeff_dot hP i j,
      show linear (L *ᵥ e k) (L *ᵥ e l) = P⁻¹ k l by
      simpa [S, L] using score_coeff_dot hP k l,
      show linear (L *ᵥ e i) (L *ᵥ e k) = P⁻¹ i k by
      simpa [S, L] using score_coeff_dot hP i k,
      show linear (L *ᵥ e j) (L *ᵥ e l) = P⁻¹ j l by
      simpa [S, L] using score_coeff_dot hP j l,
      show linear (L *ᵥ e i) (L *ᵥ e l) = P⁻¹ i l by
      simpa [S, L] using score_coeff_dot hP i l,
      show linear (L *ᵥ e j) (L *ᵥ e k) = P⁻¹ j k by
      simpa [S, L] using score_coeff_dot hP j k]
  have hstd : Mean volume
      ((P⁻¹ i j) * (P⁻¹ k l) + (P⁻¹ i k) * (P⁻¹ j l) + (P⁻¹ i l) * (P⁻¹ j k))
      (fun z : Space d => (L *ᵥ z) i * (L *ᵥ z) j * (L *ᵥ z) k * (L *ᵥ z) l *
        gauss (d := d) 1 z) := by
    have hv := hs.change_value hval
    exact hv.congr (fun z => by
      rw [linear_score_coord L hLsym i z, linear_score_coord L hLsym j z,
        linear_score_coord L hLsym k z, linear_score_coord L hLsym l z])
  have hf : Continuous (fun s : Space d => s i * s j * s k * s l) := by fun_prop
  have hstd' : Mean volume
      ((P⁻¹ i j) * (P⁻¹ k l) + (P⁻¹ i k) * (P⁻¹ j l) + (P⁻¹ i l) * (P⁻¹ j k))
      (fun z : Space d => ((CFC.sqrt P)⁻¹ *ᵥ z) i * ((CFC.sqrt P)⁻¹ *ᵥ z) j *
        ((CFC.sqrt P)⁻¹ *ᵥ z) k * ((CFC.sqrt P)⁻¹ *ᵥ z) l * gauss (d := d) 1 z) := by
    simpa [S, L] using hstd
  simpa [score] using mean_score_test hP Y
    (fun s => s i * s j * s k * s l) hf _ hstd'

end Flex
end
end Landau.Sharp
