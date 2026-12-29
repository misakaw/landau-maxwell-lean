module
public import Sharp.LimitCost29Precision
public import Sharp.Sill29Frame
public import Sharp.SingleAxis29Parts
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Aperture
open Sill (Frame State)
open SingleAxis (block join)
open Hinge (precision corrected adjusted)
open LimitCost (intercept slope)
variable {q : ℕ} {k : Fin (q+1)}

theorem precision_main_block (f : Frame) (x : State q) (T δ ξ : ℝ)
    (hHot0 : intercept k T δ ξ k k - slope k T δ ξ k k * f.m = 1 / f.m)
    (hHotC : slope k T δ ξ k k * f.B * f.N = f.S * f.N / f.m)
    (hHC0 : ∀ i, intercept k T δ ξ k (k.succAbove i) = 0)
    (hHC1 : ∀ i, slope k T δ ξ k (k.succAbove i) * f.N = f.N / f.m)
    (hCH0 : ∀ i, intercept k T δ ξ (k.succAbove i) k = 0)
    (hCH1 : ∀ i, slope k T δ ξ (k.succAbove i) k * f.N = f.N / f.m)
    (hCC0 : ∀ i j,
      intercept k T δ ξ (k.succAbove i) (k.succAbove j) -
        slope k T δ ξ (k.succAbove i) (k.succAbove j) * f.b * Sill.diag i j =
          Sill.diag i j)
    (hCC1 : ∀ i j,
      slope k T δ ξ (k.succAbove i) (k.succAbove j) * f.S * f.N = f.N * f.B / f.m) :
    precision k T δ ξ (f.main k 1 x) =
      block k ((1 - f.S * f.N * Sill.tr x.C) / f.m)
        (fun i => -(f.N / f.m) * x.R i)
        (fun i j => Sill.diag i j + (f.N * f.B / f.m) * x.C i j) := by
  ext a b
  rcases Fin.eq_self_or_eq_succAbove k a with ha | ⟨i, rfl⟩
  · subst a
    rcases Fin.eq_self_or_eq_succAbove k b with hb | ⟨j, rfl⟩
    · subst b
      rw [LimitCost.entry]
      simp only [Sill.Frame.main, Sill.Frame.top, SingleAxis.block_hh]
      simp only [one_mul]
      linear_combination hHot0 - Sill.tr x.C * hHotC
    · rw [LimitCost.entry]
      simp only [Sill.Frame.main, Sill.Frame.side, SingleAxis.block_hc]
      rw [hHC0 j]
      linear_combination -(x.R j) * hHC1 j
  · rcases Fin.eq_self_or_eq_succAbove k b with hb | ⟨j, rfl⟩
    · subst b
      rw [LimitCost.entry]
      simp only [Sill.Frame.main, Sill.Frame.side, SingleAxis.block_ch]
      rw [hCH0 i]
      linear_combination -(x.R i) * hCH1 i
    · rw [LimitCost.entry]
      simp only [Sill.Frame.main, Sill.Frame.base, SingleAxis.block_cc]
      simp only [one_mul]
      linear_combination (x.C i j) * hCC1 i j + hCC0 i j

theorem corrected_main_tangent_block (f : Frame) (x : State q) (e a b : ℝ) :
    corrected k a b (f.main k e x) (f.tangent k e x) =
      block k
        (f.top₁ e x - 2 * a * f.top e x)
        (fun i => f.side₁ x i - (a+b) * f.side x i)
        (fun i j => f.base₁ e x i j - 2 * b * f.base e x i j) := by
  ext r s
  rw [Hinge.corrected_entry]
  rcases Fin.eq_self_or_eq_succAbove k r with hr | ⟨i, rfl⟩
  · subst r
    rcases Fin.eq_self_or_eq_succAbove k s with hs | ⟨j, rfl⟩
    · subst s
      simp only [Sill.Frame.main, Sill.Frame.tangent, Sill.Frame.top, Sill.Frame.top₁,
        SingleAxis.block_hh, Hinge.split, ite_true]
      ring
    · have hneq : (k.succAbove j = k) = False := by
        simp [Fin.succAbove_ne]
      simp only [Sill.Frame.main, Sill.Frame.tangent, Sill.Frame.top, Sill.Frame.side,
        Sill.Frame.top₁, Sill.Frame.side₁, SingleAxis.block_hc, Hinge.split,
        ite_true, hneq, ite_false]
  · rcases Fin.eq_self_or_eq_succAbove k s with hs | ⟨j, rfl⟩
    · subst s
      have hneq : (k.succAbove i = k) = False := by
        simp [Fin.succAbove_ne]
      simp only [Sill.Frame.main, Sill.Frame.tangent, Sill.Frame.side, Sill.Frame.side₁,
        SingleAxis.block_ch, Hinge.split, hneq, ite_false, ite_true]
      ring
    · have hi : (k.succAbove i = k) = False := by simp [Fin.succAbove_ne]
      have hj : (k.succAbove j = k) = False := by simp [Fin.succAbove_ne]
      simp only [Sill.Frame.main, Sill.Frame.tangent, Sill.Frame.base, Sill.Frame.base₁,
        SingleAxis.block_cc, Hinge.split, hi, hj, ite_false]
      ring

theorem adjusted_join (a b : ℝ) (x u : Fin q → ℝ) (xh uh : ℝ) :
    adjusted k a b (join k xh x) (join k uh u) =
      join k (uh - a*xh) (fun i => u i - b*x i) := by
  funext r
  rcases Fin.eq_self_or_eq_succAbove k r with hr | ⟨i, rfl⟩
  · subst r
    simp [Hinge.adjusted, Hinge.diag, Hinge.split, Matrix.mulVec_diagonal, SingleAxis.join_hot]
  · simp [Hinge.adjusted, Hinge.diag, Matrix.mulVec_diagonal,
      Hinge.split, SingleAxis.join_cold]

end Aperture
end
end Landau.Sharp
