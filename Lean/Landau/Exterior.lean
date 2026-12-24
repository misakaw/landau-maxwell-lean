module

public import Landau.Angular

@[expose] public section

/-!
# Ordered rotations and exterior products

All ordered pairs are summed with weight one half. Unlike a choice of a
basis at each point, these formulas are meaningful at every velocity,
and use only finite sums.
-/

namespace Landau.Angular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ}

def half (A : Arr d) : ℝ := (∑ i, ∑ j, A i j) / 2

theorem half_congr {A B : Arr d} (h : ∀ i j, A i j = B i j) : half A = half B :=
  congrArg half (funext fun i => funext (h i))

theorem half_swap (A : Arr d) : half (fun i j => A j i) = half A := by
  unfold half
  rw [Finset.sum_comm]

theorem half_add (A B : Arr d) : half (fun i j => A i j+B i j) = half A + half B := by
  simp only [half,Finset.sum_add_distrib,add_div]

theorem half_sub (A B : Arr d) : half (fun i j => A i j-B i j) = half A - half B := by
  simp only [half,Finset.sum_sub_distrib,sub_div]

theorem half_mul (c : ℝ) (A : Arr d) : half (fun i j => c*A i j) = c*half A := by
  simp only [half,← Finset.mul_sum,mul_div_assoc]

theorem half_mul_right (c : ℝ) (A : Arr d) : half (fun i j => A i j*c) = half A*c := by
  simp only [half,← Finset.sum_mul,div_mul_eq_mul_div]

theorem half_zero : half (d := d) (fun _ _ => 0) = 0 := by simp [half]

theorem half_sum {ι : Type*} (s : Finset ι) (A : ι → Arr d) :
    half (fun i j => ∑ k ∈ s, A k i j) = ∑ k ∈ s, half (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [half_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [half_add,ih]

theorem half_comm (A : Fin d → Fin d → Arr d) :
    half (fun i j => half (fun k l => A i j k l)) =
    half (fun k l => half (fun i j => A i j k l)) := by
  let B := fun i j => (fun k l => A i j k l)
  have h : half (fun k l => ∑ i, ∑ j, A i j k l) =
      ∑ i, ∑ j, half (B i j) := by
    rw [half_sum Finset.univ (fun i k l => ∑ j, A i j k l)]
    exact Finset.sum_congr rfl fun i _ => half_sum Finset.univ (B i)
  change (∑ i, ∑ j, half (B i j))/2 = half (fun k l => (∑ i, ∑ j, A i j k l)/2)
  rw [← h]
  simp only [half,div_eq_mul_inv,← Finset.sum_mul]

def wedge (u v : Vec d) : Arr d := fun i j => u i*v j - u j*v i
def contract (A B : Arr d) : ℝ := half (fun i j => A i j * B i j)

theorem dot_comm (u v : Vec d) : dot u v = dot v u := by simp [dot,mul_comm]

theorem wedge_swap (u v : Vec d) (i j : Fin d) :
    wedge u v j i = -wedge u v i j := by unfold wedge; ring

theorem contract_comm (A B : Arr d) : contract A B = contract B A :=
  half_congr fun _ _ => mul_comm _ _

theorem contract_add (A B C : Arr d) :
    contract (fun i j => A i j+B i j) C = contract A C + contract B C := by
  simp only [contract,add_mul,half_add]

theorem contract_add_right (A B C : Arr d) :
    contract A (fun i j => B i j+C i j) = contract A B + contract A C := by
  simp only [contract,mul_add,half_add]

theorem contract_wedge (v w x y : Vec d) :
    contract (wedge v w) (wedge x y) = dot v x*dot w y - dot v y*dot w x := by
  have h : contract (wedge v w) (wedge x y) =
      (pair (tensor v w) (tensor x y) - pair (tensor v w) (tensor y x)
        - pair (tensor w v) (tensor x y) + pair (tensor w v) (tensor y x)) / 2 := by
    unfold contract half pair
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold tensor wedge
    ring
  simp only [h,pair_tensors]
  ring

theorem proj_symm (n : Vec d) (i j : Fin d) : proj n i j = proj n j i := by
  simp [proj,ident,tensor,eq_comm,mul_comm]

theorem proj_dot (n g : Vec d) (i : Fin d) :
    dot (proj n i) g = g i - n i * dot n g := by
  simp [dot,proj,ident,tensor,sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]

theorem dot_proj (n g : Vec d) (i : Fin d) :
    dot g (proj n i) = g i - n i * dot n g := by rw [dot_comm,proj_dot]

theorem trace_contraction (n v : Vec d) (i : Fin d) :
    (∑ k, n k * wedge n v k i) = dot n n * v i - n i * dot n v := by
  unfold wedge dot
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem trace_pair (A : Arr d) (g : Vec d) :
    (∑ i, g i * dot g (A i)) = pair A (tensor g g) := by
  unfold pair dot tensor
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end
end Landau.Angular
