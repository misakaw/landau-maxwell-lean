module
public import Sharp.TriMoment28Uniform
public import Sharp.TriMoment28Weights
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

def Four (i : Coord) := [i.val,i.val,i.val,i.val]

variable (J : Scheme) (m : Mode)

theorem fourth_step {e : ℝ} (he : e^2=h*factor h) (w : State) (i : Coord) :
    J.branches m q h e w (fun v => (v i)^4) =
      (w i)^4 + h*J.drift m (Four i) q h 1 w := by
  have heq (v : State) : mono (lift v) (Four i) = v i^4 := by
    simp only [Four,mono,lift,ix_val]
    ring
  simpa only [heq] using J.branch_average m (q:=q) w (Four i) he

theorem growth_step {e : ℝ} (he : e^2=h*factor h) (w : State) :
    J.branches m q h e w growth =
      growth w + h*∑ i, J.drift m (Four i) q h 1 w := by
  have heq := Finset.sum_congr (s₁:=Finset.univ) rfl
    (fun i _ => fourth_step J m (q:=q) he w i)
  simp only [Scheme.branches,Scheme.average,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum] at heq
  unfold Scheme.branches Scheme.average growth
  linarith only [heq]

def GrowthBound (C : ℝ) : Prop :=
  ∀ q ∈ Icc (0:ℝ) 1, ∀ h ∈ Icc (0:ℝ) 1, ∀ e, e^2=h*factor h →
    ∀ P : Average, P.next J m q h e growth ≤ (1+C*h)*P growth

theorem exists_growth : ∃ C : ℝ, 0 ≤ C ∧ GrowthBound J m C := by
  choose B hB h using fun i => J.uniform_bound m (Four i) (by simp [Four])
  refine ⟨∑ i, B i, Finset.sum_nonneg (fun i _ => hB i),?_⟩
  intro q hq t ht e he P
  rw [← P.scale]
  apply P.mono
  intro w
  rw [growth_step J m he]
  have hb : (∑ i, J.drift m (Four i) q t 1 w) ≤ (∑ i, B i)*growth w := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (le_abs_self _).trans (h i _ hq _ ht w)
  linarith only [mul_le_mul_of_nonneg_left hb ht.1]

def massRow : Row ι → ℝ
  | [] => 0
  | (a,_,_)::tail => |(a:ℝ)|+massRow tail

theorem massRow_nonneg (L : Row ι) : 0 ≤ massRow L := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih =>
    obtain ⟨a,j,i⟩ := a
    rw [massRow]
    exact add_nonneg (abs_nonneg _) ih

variable {U V : ι → ℝ}

theorem row_bound (hq : q ∈ Icc (0:ℝ) 1) (L : Row ι)
    (hu : ∀ i, |U i-V i| ≤ c) :
    |weighted q U L-weighted q V L| ≤ massRow L*c := by
  induction L with
  | nil => simp only [weighted,massRow,sub_zero,abs_zero,zero_mul,le_refl]
  | cons a L ih =>
    obtain ⟨a,j,i⟩ := a
    have hj : |q^j| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hq.1 _)]
      exact pow_le_one₀ hq.1 hq.2
    rw [weighted,weighted,massRow,add_mul,add_sub_add_comm,← mul_sub]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hj) (hu i)
      (abs_nonneg _) (abs_nonneg _)

variable (M : Model ι) [Fintype ι]

def size := ∑ i : ι, massRow (M.table.terms i) / M.table.rate

theorem size_nonneg : 0 ≤ size M := Finset.sum_nonneg (fun _ _ =>
  div_nonneg (massRow_nonneg _) (Nat.cast_nonneg _))

theorem sys_bound (hq : q ∈ Icc (0:ℝ) 1) (hc : 0 ≤ c)
    (hu : ∀ i, |U i-V i| ≤ c) (i : ι) :
    |M.table.system q U i-M.table.system q V i| ≤ size M*c := by
  rw [Table.system,Table.system,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg M.table.rate : (0:ℝ) ≤ M.table.rate)]
  refine (div_le_div_of_nonneg_right (row_bound hq _ hu) (Nat.cast_nonneg _)).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (f:=fun k => massRow (M.table.terms k) / M.table.rate)
    (fun _ _ => div_nonneg (massRow_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ i)) hc

#print axioms exists_growth
#print axioms sys_bound

end
end Landau.Sharp.TriMoment
