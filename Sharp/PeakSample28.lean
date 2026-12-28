module
public import Sharp.PeakLabels28
public import Sharp.PeakCeiling28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Peak

open Landau.Velocity.Atom Landau.Dynamics

variable {m : ℕ} {A : Cloud (Fin m) d}


variable {C : ℝ}

/-- An explicit normalized point gives nonemptiness even if a threshold
is negative. The label set may be much larger than the true support. -/
theorem few_of_card {ι : Type} [Fintype ι] (B : Cloud ι d)
    (hB : Fintype.card ι ≤ d*d+d+2) : FewAtoms B.start := by
  classical
  let S := Finset.univ.image B.z
  have hS : S.card ≤ d*d+d+2 :=
    Finset.card_image_le.trans ((Finset.card_univ (α := ι)).trans_le hB)
  refine ⟨S,hS,?_⟩
  rw [ae_iff]
  change B.start (↑S : Set (Space d))ᶜ = 0
  rw [Cloud.start,B.apply_combination _ S.measurableSet.compl]
  apply Finset.sum_eq_zero
  intro i hi
  have h : B.z i ∈ S := Finset.mem_image.mpr ⟨i,hi,rfl⟩
  simp [Measure.dirac_apply',S.measurableSet.compl,h]

variable [NeZero d]

theorem below_sup (hd : 2 ≤ d) (E : Experiment d) (ht : 0 < t)
    (h : C < scaledSupremum d t) :
    ∃ ρ : Measure (Space d), Standard ρ ∧ FewAtoms ρ ∧ C < ScaledD (E.pathLaw ρ) t := by
  by_cases hp : 0 ≤ C
  · have hn : ¬ ∀ ξ : Curve d, MomentFlow ξ → ScaledD ξ t ≤ C :=
      fun hw => h.not_ge (Small.fixed_moment_bound hd ht hw)
    push Not at hn
    obtain ⟨ξ,hξ,hc⟩ := hn
    obtain ⟨ρ,hs,hf,_,hr⟩ := atomic_violation E hd hξ ht hp hc
    exact ⟨ρ,hs,hf,hr⟩
  exact ⟨_,Beams.standard (0 : Fin d),few_of_card _ (by simp),
    lt_of_lt_of_le (lt_of_not_ge hp) (mul_nonneg (exp_pos ht).le ENNReal.toReal_nonneg)⟩

theorem sampling (hd : 2 ≤ d) (E : Experiment d) {τ : ℕ → ℝ} (hτ : ∀ n, 0 < τ n) :
    ∃ ρ : ℕ → Measure (Space d), (∀ n, Standard (ρ n)) ∧ (∀ n, FewAtoms (ρ n)) ∧
      Tendsto (fun n => scaledSupremum d (τ n) - ScaledD (E.pathLaw (ρ n)) (τ n))
        atTop (𝓝 0) := by
  choose ρ hs hf h using fun n => below_sup hd E (hτ n)
    (sub_lt_self (scaledSupremum d (τ n)) (show 0 < 1 / ((n:ℝ)+1) by positivity))
  refine ⟨ρ,hs,hf,?_⟩
  apply squeeze_zero (fun n => sub_nonneg.mpr (Small.atomic_upper E hd (hτ n) (hs n)))
    _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  exact (sub_lt_comm.mp (h n)).le

#print axioms sampling

end Peak

end
end Landau.Sharp
