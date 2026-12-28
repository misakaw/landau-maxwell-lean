module
public import Sharp.TriMoment28Stein
public import Sharp.TriMoment28Beam
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation

abbrev Outcomes (N : ℕ) := BoolPattern N × Pattern N
abbrev count (N : ℕ) := Fintype.card (Outcomes N)
abbrev Draw (N : ℕ) := Fin (count N)

def decode (N : ℕ) := (Fintype.equivFin (Outcomes N)).symm
def coin (N : ℕ) (i : Draw N) := (decode N i).1
def plane (N : ℕ) (i : Draw N) := (decode N i).2
def chance (N : ℕ) (_ : Draw N) := (count N : ℝ)⁻¹
def avg (N : ℕ) (f : Draw N → ℝ) := ∑ i, chance N i * f i

variable {N : ℕ}

theorem count_pos (N : ℕ) : 0 < count N := Fintype.card_pos

theorem chance_pos (N : ℕ) (i : Draw N) : 0 < chance N i :=
  inv_pos.mpr (Nat.cast_pos.mpr (count_pos N))

theorem chance_nonneg (N : ℕ) (i : Draw N) : 0 ≤ chance N i := (chance_pos N i).le

theorem chance_sum (N : ℕ) : ∑ i, chance N i = 1 := by
  have h : 0 < (count N : ℝ) := Nat.cast_pos.mpr (count_pos N)
  simpa only [chance,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (mul_inv_cancel₀ h.ne')

theorem avg_split (N : ℕ) (f : BoolPattern N → Pattern N → ℝ) :
    avg N (fun i => f (coin N i) (plane N i)) =
      Arc.uniform (fun τ => uniform (fun σ => f τ σ)) := by
  have he : (∑ i, f (coin N i) (plane N i)) = ∑ x : Outcomes N, f x.1 x.2 :=
    Fintype.sum_equiv (decode N) _ _ (fun _ => rfl)
  unfold avg chance Arc.uniform uniform
  rw [← Finset.mul_sum,he,Fintype.sum_prod_type,← Finset.mul_sum]
  simp only [count,Outcomes,Fintype.card_prod,Nat.cast_mul,mul_inv_rev]
  ring

theorem avg_plane (N : ℕ) (f : Pattern N → ℝ) :
    avg N (fun i => f (plane N i)) = uniform f :=
  (avg_split N (fun _ σ => f σ)).trans (Angular.uniform_const _ _)

theorem avg_coin (N : ℕ) (f : BoolPattern N → ℝ) :
    avg N (fun i => f (coin N i)) = Arc.uniform f := by
  rw [avg_split N (fun τ _ => f τ)]
  simp only [uniform_const]

theorem avg_estimate {f : BoolPattern N → Pattern N → ℝ} {g : BoolPattern N → ℝ}
    (hc : ∀ τ, uniform (f τ) ≤ g τ) (hg : Arc.uniform g ≤ c) :
    avg N (fun i => f (coin N i) (plane N i)) ≤ c := by
  rw [avg_split]
  exact (Angular.uniform_mono hc).trans hg

theorem avg_const {f : BoolPattern N → Pattern N → ℝ}
    (hc : ∀ τ, uniform (f τ) ≤ c) : avg N (fun i => f (coin N i) (plane N i)) ≤ c :=
  avg_estimate (g:=fun _ => c) hc (Angular.uniform_const _ _).le

theorem avg_mono {f g : Draw N → ℝ} (h : ∀ i, f i ≤ g i) : avg N f ≤ avg N g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (chance_nonneg N i)

theorem avg_scale (N : ℕ) (k : ℝ) (f : Draw N → ℝ) :
    avg N (fun i => k*f i) = k*avg N f := by
  rw [avg,avg,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem avg_add (N : ℕ) (f g : Draw N → ℝ) :
    avg N (fun i => f i + g i) = avg N f + avg N g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

theorem avg_value (N : ℕ) (k : ℝ) : avg N (fun _ => k) = k := by
  rw [avg,← Finset.sum_mul,chance_sum,one_mul]

end Rotation

#print axioms Rotation.avg_split
#print axioms Rotation.avg_const

end
end Landau.Sharp.TriMoment
