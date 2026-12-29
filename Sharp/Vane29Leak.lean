module
public import Sharp.Vane29Trace
public import Sharp.Keel29Chord
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Vane
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}
open Flex (Mat)
open Sway (Track changeCov changeVec)
open scoped Matrix MatrixOrder
variable {x z L : Space d} {k : Fin d} {Q : Mat d}
open Branch (Mesh)
open Rim (Orth orbit later)
open Trace29 (pathHeatStep pathDriftStep rotatedFamily physicalStepVariance)
variable {m : Mesh d T} {w : m.Words}
open Arch (amount time start output point spread subtract scaleAt)
variable {ι : Type*} [Fintype ι] {J : Cloud ι d} {M : Space d} {ε η : ℝ}
open scoped BigOperators
open Arch (raw units raw_upper raw_floor)
open Keel (low high)
variable {b : Fin d} {W B : ℝ}

theorem off_loss (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc 0 (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (hy : ξ ≤ 1/10)
    (m : Mesh d T) (k : Fin d) (w : m.Words) (hb : b ≠ k) :
    Keel.kernel m k δ ξ w b b ≤ Arch.spread m k w δ ξ k k := by
  let l := low d T δ ξ
  let p := high d T δ ξ
  let Q := raw m k w δ ξ
  let h := chartUnit d (amount T δ ξ) (time ξ)
  have hh : 0 < h := Vista.unit_pos hd (Arch.time_pos hξ) (Arch.amount_mem hT hδ hξ)
  have he : h^2 ≤ l := Vista.normalized_precision hd (Arch.time_pos hξ)
    (by rwa [Arch.scale_time hξ.2]) (Arch.amount_mem hT hδ hξ)
  have hl : 0 < l := (sq_pos_of_pos hh).trans_le he
  have hp : 0 < p := Arch.cap_pos hd (Arch.time_pos hξ) (Arch.amount_mem hT hδ hξ)
  have ht : Q.trace = l+((d:ℝ)-1)*p :=
    (tr hd hT hξ m k w δ).trans ((widths_sum (d:=d) (by omega) (amount T δ ξ)
      (time ξ)).trans (by rw [Arch.scale_time hξ.2])).symm
  have ha : l+p-Q b b ≤ Q k k := leak (raw_upper m k w hd hT hδ hξ) ht hb
  have hn : 0 ≤ Q k k := by
    have hu : 0 ≤ (Q-l • (1 : Mat d)) k k :=
      (Matrix.le_iff.mp (raw_floor m k w hd hT hδ hξ hy)).diag_nonneg
    simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,
      mul_one] at hu
    linarith only [hu,hl]
  calc
    Keel.kernel m k δ ξ w b b = (l+p-Q b b)/l := by
      simp only [Keel.kernel,Sway.change_entry,units,ite_eq_right hb,Keel.secant,
        Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one]
      change Real.sqrt p * ((l*p)⁻¹ * (l+p-Q b b)) * Real.sqrt p = _
      rw [mul_right_comm,← sq,Real.sq_sqrt hp.le]
      field_simp
    _ ≤ Q k k/l := div_le_div_of_nonneg_right ha hl.le
    _ ≤ Q k k/h^2 := div_le_div_of_nonneg_left hn (sq_pos_of_pos hh) he
    _ = Arch.spread m k w δ ξ k k := by
      simp only [Arch.spread,Sway.change_entry,scaleAt,Arch.stretch,units,ite_true]
      change Q k k/h^2 = h⁻¹ * Q k k * h⁻¹
      ring

theorem off_precision (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc 0 (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (hy : ξ ≤ 1/10)
    (m : Mesh d T) (k : Fin d) (w : m.Words) (hb : b ≠ k) :
    (Arch.spread m k w δ ξ)⁻¹ b b ≤ Arch.spread m k w δ ξ k k := by
  have hv : 0 ≤ (Keel.kernel m k δ ξ w - (Arch.spread m k w δ ξ)⁻¹) b b :=
    (Matrix.le_iff.mp (Keel.inv_le hd hT hδ hξ hy m k w)).diag_nonneg
  exact (sub_nonneg.mp hv).trans (off_loss hd hT hδ hξ hy m k w hb)

#print axioms off_precision

end Vane
end
end Landau.Sharp
