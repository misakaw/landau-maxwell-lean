module

public import Landau.MixedTerms
public import Landau.VelocitySlice

@[expose] public section

/-!
# Expansion and separation of the local source

The term involving two angular derivatives has a favorable sign. The
remaining terms involve at most one rotation in each differentiated
factor and can be integrated using only a weighted Hessian bound.
-/

namespace Landau.Velocity
open MeasureTheory Angular
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000

variable {d : ℕ} (M : Fin d → ℝ) (q : ℝ) (u : Space d → ℝ) (x : Space d)

theorem sum_weights (F : Channel d → ℝ) :
    (∑ c, weights M q c * F c) =
      (∑ i, M i * F (.inl i)) + (1/q)*half (fun i j => F (.inr (i,j))) := by
  rw [channels]
  simp only [weights,← Finset.mul_sum,half,div_eq_mul_inv,mul_inv_rev]
  ring

theorem swap_half (F : Fin d → Arr d) :
    (∑ k, M k * (1/q * half (F k))) =
      1/q * half (fun i j => ∑ k, M k*F k i j) := by
  rw [half_sum Finset.univ (fun k i j => M k*F k i j),Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [half_mul]
  ring

theorem sum_channels_twice (A : Channel d → Channel d → ℝ) :
    (∑ a, weights M q a * ∑ b, weights M q b * A a b) =
    (∑ i, ∑ j, M i*M j * A (.inl i) (.inl j)) +
    1/q * half (fun i j => ∑ k, M k *
      (A (.inl k) (.inr (i,j)) + A (.inr (i,j)) (.inl k))) +
    1/q^2 * half (fun k l => half (fun i j => A (.inr (i,j)) (.inr (k,l)))) := by
  rw [sum_weights]
  simp_rw [sum_weights]
  have hm : (∑ i, M i * ∑ j, M j * A (.inl i) (.inl j)) =
      ∑ i, ∑ j, M i*M j * A (.inl i) (.inl j) := by
    simp only [Finset.mul_sum,mul_assoc]
  simp only [mul_add,Finset.sum_add_distrib]
  rw [hm,swap_half M q (fun k i j => A (.inl k) (.inr (i,j)))]
  rw [half_add,half_mul,half_add]
  rw [half_comm (fun i j k l => A (.inr (i,j)) (.inr (k,l)))]
  ring

def cartBlock :=
  ∑ i, ∑ j, M i*M j*(D i (D j u) x)^2

def mixedBlock :=
  half fun i j => ∑ k, M k*(D k (rot i j u) x)^2

def adjust :=
  half fun i j => (M i-M j) * correction u x i j

def driftRate (i : Fin d) := 4*(d:ℝ)*(1-M i)/q

def firstBlock :=
  ∑ i, (driftRate M q i + 2*M i)*(D i u x)^2

def finiteSource :=
  firstBlock M q u x - 2*cartBlock M u x - 4/q*mixedBlock M u x - 2/q*adjust M u x

def angularSource := 2/q^2*Rotation.N u x

theorem angularSource_nonneg : 0 ≤ angularSource q u x := by
  unfold angularSource Rotation.N
  apply mul_nonneg (by positivity)
  apply div_nonneg _ (by norm_num)
  refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_
  apply div_nonneg _ (by norm_num)
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

variable {u}

theorem gamma2_expansion (hu : ContDiff ℝ ∞ u) :
    gamma2 (weights M q) u x =
      cartBlock M u x + 1/q*(2*mixedBlock M u x + adjust M u x) + 1/q^2 * Rotation.N u x := by
  unfold gamma2
  rw [sum_channels_twice M q (secondTerm u x)]
  simp_rw [fun i j => second_cartesian i j x hu,fun i j => mixed_sum i j x M hu]
  rw [second_spins x hu,half_add,half_mul]
  rfl

theorem first_expansion :
    gamma (slide (driftRate M q)) u x +
      2*gamma (fun a => weights M q a*degree a) u x = firstBlock M q u x := by
  unfold gamma carré firstBlock
  rw [channels,channels]
  simp only [slide,degree,weights,zero_mul,mul_zero,mul_one,Finset.sum_const_zero,add_zero,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by dsimp [X,direction,Direction.act]; ring

theorem source_split (hu : ContDiff ℝ ∞ u) :
    source (weights M q) (slide (driftRate M q)) u x =
      finiteSource M q u x - angularSource q u x := by
  unfold source finiteSource angularSource
  rw [first_expansion,gamma2_expansion M q x hu]
  ring

theorem local_balance (hu : ContDiff ℝ ∞ u) :
    energyRate (weights M q) (slide (driftRate M q)) u (logRate (weights M q) u) x =
    generator (weights M q) (localEnergy (weights M q) u) x +
      Real.exp (u x)*finiteSource M q u x - Real.exp (u x)*angularSource q u x := by
  rw [local_identity _ _ x hu,source_split M q x hu]
  ring

end
end Landau.Velocity
