module
public import Sharp.TriMoment28CovBounds
public import Sharp.TriMoment28PriceCols
public import Sharp.TriMoment28ColdTrace
public import Sharp.TriMoment28Wedge
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation

open scoped Matrix
open Estimates (costAt)
open TriGauss (squareTrace)
variable {N : ℕ}

def column (q : ℝ) (N : ℕ) (σ : Pattern N) (i : ℕ) :=
  track rule .column (initial i) q N N σ

def initialVec (i : ℕ) := vec (initial i)
def col (q : ℝ) (N : ℕ) (σ : Pattern N) (i : ℕ) :=
  linear q N N σ *ᵥ initialVec i
def dcol (q : ℝ) (N : ℕ) (σ : Pattern N) (i : ℕ) := dvec (column q N σ i)

def covFlow (q : ℝ) (N : ℕ) (σ : Pattern N) :=
  flowSigma q (terminal rule Cov.model q N σ)
def gamma (q : ℝ) (N : ℕ) (σ : Pattern N) :=
  corrected q (baseCov q N σ) (covFlow q N σ)
def gap (q : ℝ) (N : ℕ) (σ : Pattern N) :=
  deltaChart (Estimates.width q) (baseCov q N σ)

theorem column_eval (q : ℝ) (N : ℕ) (σ : Pattern N) (i : ℕ) :
    vec (column q N σ i) = col q N σ i :=
  vector_word _ _ _ _ _

theorem start_zero (i : ℕ) (hi : i < 3 ∨ i = 99) : mat (initial i) = 0 := by
  have hz (n : Coord) (hn : 6 ≤ n.val) : initial i n = 0 := by
    exact ite_eq_right (show n.val ≠ i by omega)
  rw [mat,hz 6 (by decide),hz 7 (by decide),hz 8 (by decide),hz 9 (by decide),hz 10 (by decide)]
  ext j k
  fin_cases j <;> fin_cases k <;> norm_num [sym]

theorem sigma_end (hq : q ∈ Ico (1/2:ℝ) 1) (hn : 0 < N) (M : Model ι)
    (hm : M.seed < 3 ∨ M.seed = 99) (σ : Pattern N) :
    sigma q (terminal rule M q N σ) = baseCov q N σ := by
  rw [sigma,terminal,matrix_word ⟨hq.1,hq.2.le⟩ hn _ _ (start_zero _ hm)]
  rfl

theorem cost_end (q : ℝ) (N : ℕ) (M : Model ι) (B : Input ℝ → ℝ) (D : ℝ → ℝ) :
    costAt M B D q N =
      uniform (fun σ => B (given q (terminal rule M q N σ)) / D q) := by
  rw [uniform_div,costAt,atEnd,track_eval]
  rfl

theorem pen_column (hq : q ∈ Ico (1/2:ℝ) 1) (hn : 0 < N)
    (i : ℕ) (hi : i < 3) (σ : Pattern N) :
    pen q (column q N σ i) = metric q N σ := by
  rw [pen,sigma,column,matrix_word ⟨hq.1,hq.2.le⟩ hn _ _ (start_zero _ (.inl hi))]
  rfl

theorem sigma_cov (hq : q ∈ Ico (1/2:ℝ) 1) (hn : 0 < N) (σ : Pattern N) :
    sigma q (terminal rule Cov.model q N σ) = baseCov q N σ :=
  sigma_end hq hn _ (.inr rfl) _

end Rotation

#print axioms Rotation.sigma_cov
#print axioms Rotation.pen_column
#print axioms Rotation.cost_end

end
end Landau.Sharp.TriMoment
