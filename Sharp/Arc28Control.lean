module
public import Sharp.Arc28Growth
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


variable {P : Average} {C ε W : ℝ}

def Consistent (ε h : ℝ) : Prop :=
  ∀ q ∈ Icc (0:ℝ) 1, ∀ i : Key,
    (∀ w : State, |drift (indices i) q h 1 w-system q (features w) i| ≤ ε*growth w) ∧
    |increment q h i-system q (solution q) i| ≤ ε

theorem Average.growth_one (P : Average) : 1 ≤ P growth := by
  rw [← P.mass]
  exact P.mono _ _ one_growth

theorem Consistent.local_error (hh : Consistent ε h) (hq : q ∈ Icc (0:ℝ) 1)
    (P : Average) (i : Key) :
    |P (fun w => drift (indices i) q h 1 w) - system q P.moments i| ≤ ε*P growth := by
  have ht := P.bound (f:=fun w => drift (indices i) q h 1 w-system q (features w) i)
    (g:=fun w => ε*growth w) (hh q hq i).1
  rwa [P.sub,P.system_expect,P.scale] at ht

theorem Consistent.error (hh : Consistent ε h) (hq : q ∈ Icc (0:ℝ) 1)
    (hc : 0 ≤ c) (hp : ∀ i, |P.moments i - solution q i| ≤ c) (i : Key) :
    |P (fun w => drift (indices i) q h 1 w)-increment q h i| ≤
      size*c+ε*(P growth+1) := by
  have hd := hh.local_error hq P i
  have hf := sys_bound hq hc hp i
  have hg := (hh q hq i).2
  rw [abs_le] at hd hf hg ⊢
  constructor <;> linarith only [hd.1,hd.2,hf.1,hf.2,hg.1,hg.2]

def cost (P : Average) (ε : ℝ) := ε*(P growth+1)

theorem cost_nonneg (P : Average) (he : 0 ≤ ε) : 0 ≤ cost P ε :=
  mul_nonneg he (by linarith [P.growth_one])

def Stable (ε W q : ℝ) (P : Average) : Prop :=
  ∀ i : Key, |P.moments i - solution q i| ≤ W-cost P ε

theorem Stable.positive (hs : Stable ε W q P) : 0 ≤ W-cost P ε :=
  (abs_nonneg _).trans (hs .k1)

theorem Stable.le (hs : Stable ε W q P) (he : 0 ≤ ε) (i : Key) :
    |P.moments i - solution q i| ≤ W :=
  (hs i).trans (sub_le_self _ (cost_nonneg _ he))

theorem GrowthBound.cost_le (hg : GrowthBound C) (hc : 0 ≤ C)
    (he : 0 ≤ ε) (hq : q ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1)
    {e : ℝ} (hv : e^2=h*(2-h)) (P : Average) :
    cost (P.next q h e) ε ≤ (1+C*h)*cost P ε := by
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left (hg _ hq _ hh _ hv P) he,
    mul_nonneg he (mul_nonneg hc hh.1)]

theorem Stable.advance (hs : Stable ε W q P) (hg : GrowthBound C) (hc : 0 ≤ C)
    (he : 0 ≤ ε) (hq : q ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1)
    (hstep : Consistent ε h) {e : ℝ} (hv : e^2=h*(2-h)) :
    Stable ε ((1+(1+size+C)*h)*W) (q*(1-h)) (P.next q h e) := by
  intro i
  rw [P.next_moments hv,increment_identity,add_sub_add_comm,← mul_sub]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg hh.1]
  have hu := add_le_add (hs i)
    (mul_le_mul_of_nonneg_left (hstep.error hq hs.positive hs i) hh.1)
  have hz := cost_nonneg P he
  have hz' := hg.cost_le hc he hq hh hv P
  apply hu.trans
  change W-cost P ε+h*(size*(W-cost P ε)+cost P ε) ≤ _
  linarith only [hz',mul_nonneg hh.1 hs.positive,
    mul_nonneg (mul_nonneg hc hh.1) hs.positive,
    mul_nonneg (mul_nonneg size_nonneg hh.1) hz]

#print axioms Stable.advance

end Arc

end
end Landau.Sharp
