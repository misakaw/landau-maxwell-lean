module
public import Sharp.CellGibbs
public import Sharp.TriBayes28GaussianRegular
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

/-- The tangent bound for a discrete mixture in logarithmic coordinates.
It is valid at zero prior weights. -/
theorem log_sum_lower (w a b : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ea : ∑ i, w i*a i = A) (eb : ∑ i, w i*b i = B) :
    ∑ i, w i*a i*(Real.log (b i)-Real.log (a i)) ≤ A*(Real.log B-Real.log A) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => show
      w i*a i*(Real.log (b i)-Real.log (a i)) ≤
      w i*a i*(Real.log B-Real.log A) + w i*b i*(A/B) - w i*a i by
    have hu := mul_le_mul_of_nonneg_left (cell_gibbs (ha i) (hb i) hA hB) (hw i)
    simp only [div_eq_mul_inv] at hu ⊢
    linarith only [hu])
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ea,eb,mul_div_cancel₀ _ hB.ne',add_sub_cancel_right] at h
  exact h

def kernel (C : Fin n → TriGauss.Mat) (Y : Fin n → Point3) :=
  fun i => normal (C i) (Y i)

def field (C : Fin n → TriGauss.Mat) (Y : Fin n → Point3) :=
  fun i => score (C i) (Y i)

def law (w : Fin n → ℝ) (C : Fin n → TriGauss.Mat) (Y : Fin n → Point3) :=
  density w (kernel C Y)

def action (w : Fin n → ℝ) (C : Fin n → TriGauss.Mat) (Y V : Fin n → Point3) :=
  ∫ X, firstTerm3 w (kernel C Y) V (field C Y) X

def translated (Y V : Fin n → Point3) (t : ℝ) : Fin n → Point3 := fun i => Y i + t • V i

structure Proper (w : Fin n → ℝ) (C : Fin n → TriGauss.Mat) : Prop where
  wt : ∀ i, 0 ≤ w i
  tot : ∑ i, w i = 1
  spd : ∀ i, (C i).PosDef

variable {C : Fin n → TriGauss.Mat}

theorem Proper.pos (h : Proper w C) (Y : Fin n → Point3) (X : Point3) :
    0 < law w C Y X := gaussian_mixture_density_pos _ _ _ h.spd h.wt h.tot X

theorem Proper.regular (h : Proper w C) (Y : Fin n → Point3) :
    TriBayes.Regular w (kernel C Y) (field C Y)
      (fun i X => scoreQuadratic (C i) (Y i) 0 0 X) :=
  gaussianFamily_regular3 w C Y 0 0 h.wt h.tot h.spd (fun _ => by
    change (0:TriGauss.Mat)ᵀ = 0
    exact Matrix.transpose_zero)

#print axioms log_sum_lower
#print axioms Proper.regular

end TriEntropy
end
end Landau.Sharp
