module
public import Sharp.Roll29Generator
public import Sharp.Coins29Moments
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Roll
variable {d : ℕ}

open Flex (Mat)
open scoped Matrix
variable {A B Q : Mat d} {Y u z : Space d} {i j k : Fin d} {s t : ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Angular
open scoped BigOperators
open Seed
open March (Readout)
variable {n : ℕ} {f : Space d → ℝ} {x : Space d}

theorem turn_swap (i j : Fin d) (hf : Poly n f) :
    rot j i (rot j i f) = rot i j (rot i j f) := by
  let p : Trial d n := ⟨f,hf⟩
  have h : opR n j i = -opR n i j := by unfold opR; abel
  change rot j i (rot j i p.val) = rot i j (rot i j p.val)
  rw [← opR_val,← opR_val,h,LinearMap.neg_apply,LinearMap.neg_apply,map_neg,neg_neg]
  rfl

def away (k : Fin d) (U : Readout d) (f : Space d → ℝ) :=
  ∑ i, ∑ j, U.eval (gen (cold k i j) 0 (gen (cold k i j) 0 f))

theorem split (k : Fin d) (U : Readout d) (hf : Poly n f) :
    (∑ i, ∑ j, U.eval (rot i j (rot i j f))) =
      away k U f + 2*∑ i, U.eval (rot i k (rot i k f)) := by
  let H := fun i => U.eval (rot i k (rot i k f))
  have hz : H k = 0 := by
    have ht : rot k k (rot k k f) = fun _ => 0 := by funext v; simp [rot]
    unfold H
    rw [ht,U.zero]
  have he (i j : Fin d) :
      U.eval (rot i j (rot i j f)) =
        U.eval (gen (cold k i j) 0 (gen (cold k i j) 0 f))+
          (if j=k then H i else 0)+(if i=k then H j else 0) := by
    by_cases hi : i=k
    · subst i
      rw [turn_swap j k hf]
      by_cases hj : j=k
      · subst j
        change H k = _
        simp [cold,gen_zero,show U.eval 0 = 0 from U.zero,hz]
      change H j = _
      simp [cold,gen_zero,show U.eval 0 = 0 from U.zero,hj]
    by_cases hj : j=k
    · subst j
      change H i = _
      simp [cold,gen_zero,show U.eval 0 = 0 from U.zero,hi]
    simp only [cold,hi,hj,or_self,ite_false,gen_pair,add_zero]
  have hh (i : Fin d) :
      (∑ j, if i=k then H j else 0) = if i=k then ∑ j, H j else 0 := by
    by_cases h : i=k <;> simp [h]
  conv_lhs => simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',hh,Finset.mem_univ,ite_true]
  change away k U f+(∑ i, H i)+(∑ i, H i) = away k U f+2*∑ i, H i
  ring

theorem cold_centered (k : Fin d) (U : Readout d) (hf : Poly n f) :
    (𝔼 p : Fin d × Fin d, U.eval (gen (cold k p.1 p.2) 0 f)) = 0 := by
  let Z := fun p : Fin d × Fin d => U.eval (gen (cold k p.1 p.2) 0 f)
  have he (i j : Fin d) : Z (j,i) = -Z (i,j) := by
    have hn : gen (-cold k i j) 0 f = fun x => -1*gen (cold k i j) 0 f x := by
      funext x
      simp [gen,heat,neg_mul,Finset.sum_neg_distrib]
    change U.eval (gen (cold k j i) 0 f) = -U.eval (gen (cold k i j) 0 f)
    rw [cold_skew,hn,U.mul (gen_poly _ _ hf),neg_one_mul]
  have hh : (𝔼 p, Z p) = 𝔼 p, -Z p :=
    Fintype.expect_equiv (Equiv.prodComm _ _) _ _ fun p => he p.2 p.1
  change (𝔼 p, Z p) = 0
  simp only [Fintype.expect_eq_sum_div_card,Finset.sum_neg_distrib,neg_div] at hh ⊢
  linarith

#print axioms split
#print axioms cold_centered

end Roll
end
end Landau.Sharp
