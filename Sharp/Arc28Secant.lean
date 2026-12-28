module
public import Sharp.Arc28Solution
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


def change (q h : ℝ) : Powers → ℝ
  | [] => 0
  | (a,j)::tail => -(a:ℝ)*q^j*(∑ i ∈ Finset.range j, (1-h)^i)+change q h tail

def increment (q h : ℝ) (i : Key) := change q h (powers i)/denominator i

theorem change_identity (q h : ℝ) (p : Powers) :
    value (q*(1-h)) p = value q p + h*change q h p := by
  induction p with
  | nil => simp [value,change]
  | cons v p ih =>
    obtain ⟨a,j⟩ := v
    have hg := geom_sum_mul (1-h) j
    simp only [value,change,ih,mul_pow]
    linarith only [congrArg (fun t => (a:ℝ)*q^j*t) hg]

theorem change_at_zero (q : ℝ) (p : Powers) : change q 0 p = speed q p := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    obtain ⟨a,j⟩ := v
    simp only [change,speed,ih,sub_zero,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring

theorem increment_identity (q h : ℝ) (i : Key) :
    solution (q*(1-h)) i = solution q i + h*increment q h i := by
  rw [solution,change_identity,solution,increment,add_div,← mul_div_assoc]

theorem increment_zero (q : ℝ) (i : Key) : increment q 0 i = slope q i := by
  rw [increment,change_at_zero,slope]

theorem change_continuous (p : Powers) : Continuous (fun z : ℝ × ℝ => change z.1 z.2 p) := by
  induction p with
  | nil => exact continuous_const
  | cons v p ih =>
    obtain ⟨a,j⟩ := v
    simp only [change]
    exact Continuous.add (by fun_prop) ih

theorem increment_continuous (i : Key) : Continuous (fun z : ℝ × ℝ => increment z.1 z.2 i) :=
  (change_continuous _).div_const _

theorem value_continuous (p : Powers) : Continuous (fun q : ℝ => value q p) := by
  induction p with
  | nil => exact continuous_const
  | cons v p ih =>
    obtain ⟨a,j⟩ := v
    simp only [value]
    exact Continuous.add (by fun_prop) ih

theorem solution_continuous : Continuous solution :=
  continuous_pi fun _ => (value_continuous _).div_const _

#print axioms increment_identity
#print axioms increment_continuous

end Arc

end
end Landau.Sharp
