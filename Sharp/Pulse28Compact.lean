module
public import Sharp.Pulse28Mesh
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Pulse

open Landau.Dynamics Landau.Velocity.Atom AngleLaw28

variable {p z x y u δ τ R : ℝ} {k X : Space 2}

def frequencies (R : ℝ) := {k : Space 2 | frequencyEnergy k ≤ R}

theorem compact_frequencies (R : ℝ) : IsCompact (frequencies R) := by
  have hc : Continuous frequencyEnergy := by unfold frequencyEnergy; fun_prop
  let lo : Space 2 := fun _ => -(1+R)
  let hi : Space 2 := fun _ => 1+R
  apply (isCompact_Icc (a:=lo) (b:=hi)).of_isClosed_subset (isClosed_le hc continuous_const)
  intro k hk
  have he : r2 k = frequencyEnergy k := by unfold r2 frequencyEnergy; rw [Fin.sum_univ_two]
  have h (i : Fin 2) : |k i| ≤ 1+R :=
    (coord_bound i k).trans (add_le_add le_rfl (he.le.trans hk))
  exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩

abbrev Params := ℝ × ℝ × Space 2

def domain (T R : ℝ) : Set Params := Icc 0 1 ×ˢ Icc 0 T ×ˢ frequencies R

theorem compact_domain (T R : ℝ) : IsCompact (domain T R) :=
  isCompact_Icc.prod (isCompact_Icc.prod (compact_frequencies R))

def test (δ : ℝ) (u : Params × Space 2) :=
  symbol δ u.1.2.1 u.1.1 u.1.2.2 u.2

theorem cont_test (δ : ℝ) : Continuous (test δ) :=
  symbol_cont (E:=Params × Space 2) (T:=fun u => u.1.2.1) (U:=fun u => u.1.1) (K:=fun u => u.1.2.2)
    (V:=fun u => u.2) δ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

theorem test_bound (hd : δ ∈ Icc (0:ℝ) 1) (T R : ℝ) (p : Params) (hp : p ∈ domain T R)
    (X : Space 2) : ‖test δ (p,X)‖ ≤ (1+2*R)*(1+r2 X) :=
  symbol_bound hd hp.2.1.1 hp.1.1 hp.2.2 X

def joined (ξ : Curve 2) (δ : ℝ) (p : Params) :=
  expected δ p.2.1 p.1 p.2.2 (ξ p.2.1)

variable {ξ : Curve 2} {T : ℝ}

theorem uniform_symbol (h : ContinuousOn (joined ξ δ) (domain T R)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Icc 0 T, ∀ τ ∈ Ico (0:ℝ) η, ∀ k, frequencyEnergy k ≤ R →
      ‖expected δ t τ k (ξ t) - expected δ t 0 k (ξ t)‖ ≤ ε := by
  have hc := (compact_domain T R).uniformContinuousOn_of_continuous h
  obtain ⟨η,hη,hu⟩ := Metric.uniformContinuousOn_iff.mp hc ε hε
  refine ⟨min 1 η,lt_min zero_lt_one hη,?_⟩
  intro t ht τ hτ k hk
  have h₁ : (τ,t,k) ∈ domain T R :=
    ⟨⟨hτ.1,(lt_min_iff.mp hτ.2).1.le⟩,ht,hk⟩
  have h₂ : ((0:ℝ),t,k) ∈ domain T R := ⟨⟨le_rfl,zero_le_one⟩,ht,hk⟩
  have hd : dist (τ,t,k) ((0:ℝ),t,k) < η := by
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq,sub_zero,abs_of_nonneg hτ.1]
    exact (lt_min_iff.mp hτ.2).2
  simpa only [dist_eq_norm] using! (hu _ h₁ _ h₂ hd).le

#print axioms cont_test
#print axioms uniform_symbol

end Pulse

end
end Landau.Sharp
