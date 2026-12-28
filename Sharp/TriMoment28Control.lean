module
public import Sharp.TriMoment28Growth
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

variable {J : Scheme} {M : Model ι} {P : Average} {C ε W : ℝ}

theorem Average.growth_one (P : Average) : 1 ≤ P growth := by
  rw [← P.mass]
  exact P.mono _ _ one_growth

theorem Scheme.Consistent.local_error (hh : J.Consistent M ε h) (hq : q ∈ Icc (0:ℝ) 1)
    (P : Average) (i : ι) :
    |P (fun w => J.drift M.mode (M.indices i) q h 1 w) - M.table.system q (P.moments M) i| ≤ ε*P growth := by
  have ht := P.bound (f:=fun w => J.drift M.mode (M.indices i) q h 1 w-M.table.system q (features M.indices (lift w)) i)
    (g:=fun w => ε*growth w) (hh q hq i).1
  rwa [P.sub,P.system_expect,P.scale] at ht

theorem Scheme.Consistent.error [Fintype ι] (hh : J.Consistent M ε h) (hq : q ∈ Icc (0:ℝ) 1)
    (hc : 0 ≤ c) (hp : ∀ i, |P.moments M i - M.table.sol q i| ≤ c) (i : ι) :
    |P (fun w => J.drift M.mode (M.indices i) q h 1 w)-increment M q h i| ≤
      size M*c+ε*(P growth+1) := by
  have hd := hh.local_error hq P i
  have hf := sys_bound M hq hc hp i
  have hg := (hh q hq i).2
  rw [abs_le] at hd hf hg ⊢
  constructor <;> linarith only [hd.1,hd.2,hf.1,hf.2,hg.1,hg.2]

def cost (P : Average) (ε : ℝ) := ε*(P growth+1)

theorem cost_nonneg (P : Average) (he : 0 ≤ ε) : 0 ≤ cost P ε :=
  mul_nonneg he (by linarith [P.growth_one])

def Stable (M : Model ι) (ε W q : ℝ) (P : Average) : Prop :=
  ∀ i : ι, |P.moments M i - M.table.sol q i| ≤ W-cost P ε

theorem Stable.positive [Nonempty ι] (hs : Stable M ε W q P) : 0 ≤ W-cost P ε :=
  (abs_nonneg _).trans (hs (Classical.arbitrary ι))

theorem Stable.le (hs : Stable M ε W q P) (he : 0 ≤ ε) (i : ι) :
    |P.moments M i - M.table.sol q i| ≤ W :=
  (hs i).trans (sub_le_self _ (cost_nonneg _ he))

theorem GrowthBound.cost_le (hg : GrowthBound J M.mode C) (hc : 0 ≤ C)
    (he : 0 ≤ ε) (hq : q ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1)
    {e : ℝ} (hv : e^2=h*factor h) (P : Average) :
    cost (P.next J M.mode q h e) ε ≤ (1+C*h)*cost P ε := by
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left (hg _ hq _ hh _ hv P) he,
    mul_nonneg he (mul_nonneg hc hh.1)]

theorem Stable.advance [Fintype ι] [Nonempty ι] (hs : Stable M ε W q P) (hg : GrowthBound J M.mode C) (hc : 0 ≤ C)
    (he : 0 ≤ ε) (hq : q ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1)
    (hstep : J.Consistent M ε h) {e : ℝ} (hv : e^2=h*factor h) :
    Stable M ε ((1+(1+size M+C)*h)*W) (q*(1-h)) (P.next J M.mode q h e) := by
  intro i
  rw [P.next_moments M J hv,increment_identity,add_sub_add_comm,← mul_sub]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg hh.1]
  have hu := add_le_add (hs i)
    (mul_le_mul_of_nonneg_left (hstep.error hq hs.positive hs i) hh.1)
  have hz := cost_nonneg P he
  have hz' := hg.cost_le (M:=M) hc he hq hh hv P
  apply hu.trans
  change W-cost P ε+h*(size M*(W-cost P ε)+cost P ε) ≤ _
  linarith only [hz',mul_nonneg hh.1 hs.positive,
    mul_nonneg (mul_nonneg hc hh.1) hs.positive,
    mul_nonneg (mul_nonneg (size_nonneg M) hh.1) hz]

#print axioms Stable.advance

end
end Landau.Sharp.TriMoment
