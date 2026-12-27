module
public import Sharp.ChordVariance
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

/-- The quadratic expressions used below are finite linear combinations
of squares. Coefficients may have either sign. -/
inductive QForm : (Space d → ℝ) → Prop where
  | zero : QForm (fun _ => 0)
  | elementary (v : Space d) : QForm (fun p => (pairV p v)^2)
  | add {f g : Space d → ℝ} (hf : QForm f) (hg : QForm g) : QForm (fun p => f p+g p)
  | scalar {f : Space d → ℝ} (c : ℝ) (hf : QForm f) : QForm (fun p => c*f p)

theorem QForm.pull {f : Space d → ℝ} (hf : QForm f) (h : ℝ) (a : Event d) :
    QForm (fun p => f (dual h a p)) := by
  induction hf with
  | zero => exact .zero
  | elementary v =>
    simp_rw [← duality]
    exact .elementary _
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | scalar c _ ih => exact .scalar c ih

theorem QForm.coord (i : Fin d) : QForm (fun x : Space d => (x i)^2) := by
  simpa only [pair_basis] using QForm.elementary (e i)

theorem QForm.radius : QForm (r2 (d := d)) := by
  suffices ∀ S : Finset (Fin d), QForm (fun p : Space d => ∑ i ∈ S, (p i)^2) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (QForm.zero (d := d))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (.coord i) ih

theorem QForm.energy (M : ℝ → Space d) (h : ℝ) (w : History d) :
    QForm (energyOf M h w) := by
  induction w with
  | nil => exact .zero
  | cons a w ih =>
    have hq : QForm (input (M (w.length*h)) h a) := by
      rcases a with ⟨i|⟨i,j⟩,b⟩
      · exact .scalar (2*count d*h*M (w.length*h) i) (.coord i)
      exact .zero
    exact .add (ih.pull _ _) hq

def polarization (f : Space d → ℝ) (i j : Fin d) :=
  (f (e i + e j) - f (e i) - f (e j))/2

theorem QForm.expand {f : Space d → ℝ} (hf : QForm f) (p : Space d) :
    f p = ∑ i, ∑ j, p i*p j * polarization f i j := by
  induction hf with
  | zero => simp [polarization]
  | elementary v =>
    have he (i j : Fin d) : polarization (fun u => (pairV u v)^2) i j = v i*v j := by
      simp only [polarization]
      rw [pair_comm _ v,pair_add,pair_comm (e i) v,pair_comm (e j) v,pair_basis,pair_basis]
      ring
    simp_rw [he]
    rw [pairV,sq,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  | @add f g _ _ ih₁ ih₂ =>
    have he (i j : Fin d) : polarization (fun u => f u+g u) i j =
        polarization f i j + polarization g i j := by unfold polarization; ring
    simp_rw [he,mul_add,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ih₁ ih₂
  | @scalar f c _ ih =>
    have he (i j : Fin d) : polarization (fun u => c*f u) i j =
        c*polarization f i j := by unfold polarization; ring
    dsimp only
    rw [ih]
    simp_rw [he,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun _ _ => by ring

#print axioms QForm.expand

end Chord

end
end Landau.Sharp
