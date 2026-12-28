module
public import Sharp.TangentTicks28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


abbrev Traces (ι : Type) := ι → ℝ≥0 → ℝ

def point {ι : Type} (Y : Traces ι) (s : ℝ) (i : ι) := Y i s.toNNReal

def beta (c : ℝ) (z : Space q) (s : ℝ) (x : Space q) : Option (Fin q) → ℝ
  | none => Real.sqrt (q*c/base q + 4*q*s)
  | some i => z i + Real.sqrt 2*x i

def one (c : ℝ) (z : Space q) (s : ℝ) (x : Space q)
    (u w : Option (Fin q) → ℝ) :=
  ∑ i, beta c z s x i * (w i-u i)

def weighted {ι : Type} [Fintype ι] (n : ℕ) (b : ℕ → ι → ℝ)
    (W : Traces ι) :=
  ∑ k ∈ Finset.range (n+1), ∑ i, b k i * (point W (tick n (k+1)) i - point W (tick n k) i)

def variance {ι : Type} [Fintype ι] (n : ℕ) (b : ℕ → ι → ℝ) :=
  ∑ k ∈ Finset.range (n+1), delta n * ∑ i, b k i ^ 2

def coeffs (c : ℝ) (z : Space q) (n : ℕ) (Y : Traces (Fin q)) (k : ℕ) :=
  beta c z (tick n k) (point Y (tick n k))

def functional (c : ℝ) (z : Space q) (n : ℕ) (Y : Traces (Fin q))
    (W : Traces (Option (Fin q))) := weighted n (coeffs c z n Y) W

def endpoint (Y : Traces (Fin q)) : Space q := fun i => Real.sqrt 2 * Y i 1

def V (c : ℝ) (z : Space q) (n : ℕ) (Y : Traces (Fin q)) :=
  variance n (coeffs c z n Y)

theorem variance_nn {ι : Type} [Fintype ι] (n : ℕ) (b : ℕ → ι → ℝ) :
    0 ≤ variance n b :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (delta_pos n).le
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem functional_eq (c : ℝ) (z : Space q) (n : ℕ) (Y : Traces (Fin q))
    (W : Traces (Option (Fin q))) :
    functional c z n Y W =
      ∑ k ∈ Finset.range (n+1), one c z (tick n k)
        (point Y (tick n k)) (point W (tick n k)) (point W (tick n (k+1))) := rfl

theorem one_eq (c : ℝ) (z : Space q) (s : ℝ) (x : Space q)
    (u w : Option (Fin q) → ℝ) :
    one c z s x u w = Real.sqrt (q*c/base q + 4*q*s) * (w none-u none) +
      ∑ i, (z i + Real.sqrt 2*x i) * (w (some i)-u (some i)) := by
  rw [one,Fintype.sum_option]
  rfl

theorem beta_sq (hq : 0 < q) (hc : 0 ≤ c) (hs : 0 ≤ s) (z x : Space q) :
    ∑ i, beta c z s x i ^ 2 = q*c/base q + 4*q*s + r2 (z + Real.sqrt 2 • x) := by
  have hb := base_pos hq
  rw [Fintype.sum_option,beta,Real.sq_sqrt (by positivity)]
  rfl

end Tangent

end
end Landau.Sharp
