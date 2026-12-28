module
public import Sharp.TriMoment28Model
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

def change (q h : ℝ) : Series → ℝ
  | [] => 0
  | (a,j)::tail => -(a:ℝ)*q^j*(∑ i ∈ Finset.range j, (1-h)^i)+change q h tail

variable (M : Model ι)

def increment (q h : ℝ) (i : ι) := change q h (M.table.powers i)/M.table.den

theorem change_identity (q h : ℝ) (p : Series) :
    value (q*(1-h)) p = value q p + h*change q h p := by
  induction p with
  | nil => simp [value,change]
  | cons v p ih =>
    obtain ⟨a,j⟩ := v
    have hg := geom_sum_mul (1-h) j
    simp only [value,change,ih,mul_pow]
    linarith only [congrArg (fun t => (a:ℝ)*q^j*t) hg]

theorem change_at_zero (q : ℝ) (p : Series) : change q 0 p = value q (speed p) := by
  induction p with
  | nil => simp [value,speed,change]
  | cons v p ih =>
    obtain ⟨a,j⟩ := v
    simp only [change,speed,value,ih,Int.cast_mul,Int.cast_neg,Int.cast_natCast,sub_zero,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring

theorem increment_identity (q h : ℝ) (i : ι) :
    M.table.sol (q*(1-h)) i = M.table.sol q i + h*increment M q h i := by
  rw [Table.sol,change_identity,Table.sol,increment,add_div,← mul_div_assoc]

theorem increment_zero (q : ℝ) (i : ι) : increment M q 0 i = M.table.slope q i := by
  rw [increment,change_at_zero,Table.slope]

theorem change_continuous (p : Series) : Continuous (fun z : ℝ × ℝ => change z.1 z.2 p) := by
  induction p with
  | nil => exact continuous_const
  | cons v p ih =>
    obtain ⟨a,j⟩ := v
    simp only [change]
    exact Continuous.add (by fun_prop) ih

theorem increment_continuous (i : ι) : Continuous (fun z : ℝ × ℝ => increment M z.1 z.2 i) :=
  (change_continuous _).div_const _

theorem value_continuous (p : Series) : Continuous (fun q : ℝ => value q p) := by
  induction p with
  | nil => exact continuous_const
  | cons v p ih =>
    obtain ⟨a,j⟩ := v
    simp only [value]
    exact Continuous.add (by fun_prop) ih

theorem solution_continuous : Continuous M.table.sol :=
  continuous_pi fun _ => (value_continuous _).div_const _

#print axioms increment_identity
#print axioms increment_continuous

end
end Landau.Sharp.TriMoment
