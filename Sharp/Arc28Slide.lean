module
public import Sharp.Arc28Variation
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix

namespace Slide

variable {n : ℕ} {w : Fin n → ℝ} {P : Fin n → Sym} {Y V : Fin n → Point2}

/-- Translate each component in its own direction. -/
def move (Y V : Fin n → Point2) (t : ℝ) (i : Fin n) := Y i + t • V i

def relative (V : Fin n → Point2) (i j : Fin n) := V j - V i

def term (w : Fin n → ℝ) (P : Fin n → Sym) (Y : Fin n → Point2) (i : Fin n) (X : Point2) :=
  w i*(P i).normal (Y i) X * Real.log (ensemble w P Y X)

def carried (w : Fin n → ℝ) (P : Fin n → Sym) (Y V : Fin n → Point2)
    (i : Fin n) (t : ℝ) (X : Point2) :=
  w i*(P i).normal (Y i) X * Real.log (ensemble w P (move Y (relative V i) t) X)

theorem term_integrable (h : Proper w P) (Y : Fin n → Point2) (i : Fin n) :
    Integrable (term w P Y i) := by
  have hi : Continuous (term w P Y i) :=
    (continuous_const.mul ((h.pos i).smooth (Y i)).continuous).mul
      ((h.continuous Y).log (fun X => (h.lower Y X).ne'))
  apply (h.entropy_integrable Y).mono hi.aestronglyMeasurable
  filter_upwards with X
  have hu : w i*(P i).normal (Y i) X ≤ ensemble w P Y X :=
    Finset.single_le_sum (f:=fun j => w j*(P j).normal (Y j) X)
      (fun j _ => mul_nonneg (h.nonneg j) ((h.pos j).normal_pos _ _).le) (Finset.mem_univ i)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,term,entropyIntegrand,abs_mul,abs_mul (ensemble _ _ _ _),
    abs_of_pos (h.lower _ _),abs_of_nonneg (mul_nonneg (h.nonneg i) ((h.pos i).normal_pos _ _).le)]
  exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)

theorem term_move (w : Fin n → ℝ) (P : Fin n → Sym) (Y V : Fin n → Point2)
    (i : Fin n) (t : ℝ) (X : Point2) :
    term w P (move Y V t) i (X + t • V i) = carried w P Y V i t X := by
  have hh (j : Fin n) : (P j).normal (move Y V t j) (X+t • V i) =
      (P j).normal (move Y (relative V i) t j) X := by
    have hu (k : Fin 2) : (X+t • V i) k - move Y V t j k =
        X k - move Y (relative V i) t j k := by
      simp only [move,relative,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      ring
    rw [Sym.normal,Sym.normal,hu 0,hu 1]
  have hi : move Y (relative V i) t i = Y i := by simp [move,relative]
  simp only [term,carried,ensemble,hh,hi]

theorem formula (h : Proper w P) (Y V : Fin n → Point2) (t : ℝ) :
    entropy w P (move Y V t) = ∑ i, ∫ X, carried w P Y V i t X := by
  have hh (X : Point2) : entropyIntegrand (ensemble w P (move Y V t)) X =
      ∑ i, term w P (move Y V t) i X := by
    unfold term entropyIntegrand
    rw [← Finset.sum_mul]
    rfl
  unfold entropy
  simp_rw [hh]
  rw [integral_finsetSum _ (fun i _ => term_integrable h _ i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_add_right_eq_self (term w P (move Y V t) i) (t • V i)]
  simp_rw [term_move]

theorem move_zero (Y V : Fin n → Point2) : move Y V 0 = Y := by
  funext i
  simp [move]

theorem carried_zero (w : Fin n → ℝ) (P : Fin n → Sym) (Y V : Fin n → Point2)
    (i : Fin n) : carried w P Y V i 0 = term w P Y i := by
  funext X
  rw [carried,move_zero]
  rfl

#print axioms formula

end Slide

end Arc

end
end Landau.Sharp
