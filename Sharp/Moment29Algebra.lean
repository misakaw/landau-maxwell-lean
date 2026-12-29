module
public import Sharp.Moment29Read
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Moment

open Loom (Row Slots atWord)
open Recursion (Linear)
open scoped BigOperators
variable {ι α β : Type*} {n m : ℕ} {ξ : ℝ}
variable {V : Series ι} {K : ℕ → Integral ι} {a : ℕ → ℝ}
    {f g : Test ι} {P Q : Read ι}

theorem Computes.coord (ξ : ℝ) (i : ι) :
    Computes ξ (fun _ x => x i) (fun V => V 1 (fun _ => i)) := by
  refine ⟨rfl,?_⟩
  intro K V a _ hv _
  have he : monomial (fun _ : Fin 1 => i) = fun x => x i := by
    funext x
    simp only [monomial,atWord,Fin.prod_univ_one]
  simpa only [he] using hv 1 (fun _ => i)

theorem Computes.scalar {c : ℝ → ℝ} (hc : ContinuousAt c ξ) :
    Computes ξ (fun t (_ : Row ι) => c t) (fun V => c ξ * V 0 Fin.elim0) := by
  refine ⟨mul_zero _,?_⟩
  intro K V a hk hv ha
  have hu : Tendsto (fun j => K j (fun _ => 1)) atTop (𝓝 (V 0 Fin.elim0)) := by
    have he : monomial (Fin.elim0 : Slots ι 0) = fun _ => 1 := by
      funext x
      simp [monomial,atWord]
    simpa only [he] using hv 0 Fin.elim0
  refine ((hc.tendsto.comp ha).mul hu).congr' (Eventually.of_forall fun j => ?_)
  change c (a j) * K j (fun _ => 1) = _
  rw [← (hk j).scale]
  congr 1
  funext x
  exact mul_one _

theorem Computes.plus (hf : Computes ξ f P) (hg : Computes ξ g Q) :
    Computes ξ (fun t x => f t x + g t x) (fun V => P V + Q V) := by
  refine ⟨by rw [hf.zero,hg.zero,zero_add],?_⟩
  intro K V a hk hv ha
  exact ((hf.limit hk hv ha).add (hg.limit hk hv ha)).congr'
    (Eventually.of_forall fun j => ((hk j).add (f (a j)) (g (a j))).symm)

theorem Computes.minus (hf : Computes ξ f P) (hg : Computes ξ g Q) :
    Computes ξ (fun t x => f t x - g t x) (fun V => P V - Q V) := by
  refine ⟨by rw [hf.zero,hg.zero,sub_self],?_⟩
  intro K V a hk hv ha
  exact ((hf.limit hk hv ha).sub (hg.limit hk hv ha)).congr'
    (Eventually.of_forall fun j => (map_sub (hk j).map (f (a j)) (g (a j))).symm)

theorem Computes.sum {U : α → Read ι} {F : α → Test ι} (s : Finset α)
    (hf : ∀ i, Computes ξ (F i) (U i)) :
    Computes ξ (fun t x => ∑ i ∈ s, F i t x) (fun V => ∑ i ∈ s, U i V) := by
  refine ⟨Finset.sum_eq_zero fun i _ => (hf i).zero,?_⟩
  intro K V a hk hv ha
  refine (tendsto_finsetSum s (fun i _ => (hf i).limit hk hv ha)).congr' ?_
  refine Eventually.of_forall fun j => ?_
  change (∑ i ∈ s, (hk j).map (F i (a j))) = (hk j).map _
  rw [← map_sum]
  congr 1
  funext x
  simp only [Finset.sum_apply]

#print axioms Computes.scalar
#print axioms Computes.sum

end Moment
end
end Landau.Sharp
