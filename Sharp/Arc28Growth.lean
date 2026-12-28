module
public import Sharp.Arc28Uniform
public import Sharp.Arc28Weights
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


def Four (i : Coord) := [i,i,i,i]

theorem fourth_step {e : ℝ} (he : e^2=h*(2-h)) (w : State) (i : Coord) :
    ((step q h e w i)^4+(step q h (-e) w i)^4)/2 =
      (w i)^4 + h*drift (Four i) q h 1 w := by
  have heq (v : State) : mono v (Four i) = v i^4 := by
    simp only [Four,mono]
    ring
  simpa only [heq] using step_average (q:=q) w (Four i) he

theorem growth_step {e : ℝ} (he : e^2=h*(2-h)) (w : State) :
    (growth (step q h e w)+growth (step q h (-e) w))/2 =
      growth w + h*∑ i, drift (Four i) q h 1 w := by
  have heq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => fourth_step (q:=q) he w i)
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at heq
  unfold growth
  linarith only [heq]

def GrowthBound (C : ℝ) : Prop :=
  ∀ q ∈ Icc (0:ℝ) 1, ∀ h ∈ Icc (0:ℝ) 1, ∀ e, e^2=h*(2-h) →
    ∀ P : Average, P.next q h e growth ≤ (1+C*h)*P growth

theorem exists_growth : ∃ C : ℝ, 0 ≤ C ∧ GrowthBound C := by
  choose B hB h using fun i => uniform_bound (Four i) (by simp [Four])
  refine ⟨∑ i, B i, Finset.sum_nonneg (fun i _ => hB i),?_⟩
  intro q hq t ht e he P
  rw [← P.scale]
  apply P.mono
  intro w
  change (growth (step q t e w)+growth (step q t (-e) w))/2 ≤ _
  rw [growth_step he]
  have hb : (∑ i, drift (Four i) q t 1 w) ≤ (∑ i, B i)*growth w := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (le_abs_self _).trans (h i _ hq _ ht w)
  linarith only [mul_le_mul_of_nonneg_left hb ht.1]

def massRow : List Term → ℝ
  | [] => 0
  | (a,_,_)::tail => |(a:ℝ)/2|+massRow tail

theorem massRow_nonneg (L : List Term) : 0 ≤ massRow L := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih =>
    obtain ⟨a,j,i⟩ := a
    rw [massRow]
    exact add_nonneg (abs_nonneg _) ih

variable {U V : Vector}

theorem row_bound (hq : q ∈ Icc (0:ℝ) 1) (L : List Term)
    (hu : ∀ i, |U i-V i| ≤ c) :
    |row q U L-row q V L| ≤ massRow L*c := by
  induction L with
  | nil => simp only [row,massRow,sub_zero,abs_zero,zero_mul,le_refl]
  | cons a L ih =>
    obtain ⟨a,j,i⟩ := a
    have hj : |q^j| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hq.1 _)]
      exact pow_le_one₀ hq.1 hq.2
    rw [row,row,massRow,add_mul,add_sub_add_comm,← mul_sub]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hj) (hu i)
      (abs_nonneg _) (abs_nonneg _)

def size := ∑ i : Key, massRow (terms i)

theorem size_nonneg : 0 ≤ size := Finset.sum_nonneg (fun _ _ => massRow_nonneg _)

theorem sys_bound (hq : q ∈ Icc (0:ℝ) 1) (hc : 0 ≤ c)
    (hu : ∀ i, |U i-V i| ≤ c) (i : Key) :
    |system q U i-system q V i| ≤ size*c := by
  exact (row_bound hq _ hu).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f:=fun k => massRow (terms k)) (fun _ _ => massRow_nonneg _)
      (Finset.mem_univ i)) hc)

#print axioms exists_growth
#print axioms sys_bound

end Arc

end
end Landau.Sharp
