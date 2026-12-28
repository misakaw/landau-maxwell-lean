module
public import Sharp.Charge28Maximum
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Prompt
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ : ℝ}

open Landau.Paper.TwoBeamAudit


theorem Charges.original_maximum (hc : Charges) (ha : Early.Window a b) :
    IsGreatest (ENNReal.ofReal '' scores a b) (allTimes 3) := by
  rw [same_constant Early.h3]
  have hh := hc.maximum ha
  refine ⟨⟨_,hh.1,rfl⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact ENNReal.ofReal_le_ofReal (hh.2 hv)

theorem Charges.attained (hc : Charges) (ha : Early.Window a b)
    (h : 4 < Twin.bestConstant 3) :
    ∃ m : ℕ, m ≤ 10 ∧ ∃ (x : Peak.Point m 3) (t : ℝ) (u : Space 3 → ℝ),
      (x,t) ∈ Lens m a b ∧ Peak.Slice x t u ∧
      Peak.objective x t u = Twin.bestConstant 3 := by
  have hh := (hc.maximum ha).1
  rcases hh with he|he
  · exact False.elim (h.ne' he)
  obtain ⟨m,p,hp,hm⟩ := mem_iUnion.mp he
  have ht := ha.time.trans_le hp.2.1.1
  obtain ⟨u,hu,_⟩ := Peak.slice_exists Early.h3 hp.1 ht
  exact ⟨m.val,by omega,p.1,p.2,u,hp,hu,(Peak.value_eq Early.h3 hp.1 ht hu).symm.trans hm⟩

/-- A test entirely in terms of compactified initial data, physical
time, and the Fisher expression for the corresponding density. -/
def Test (a b : ℝ) : Prop :=
  ∀ m : ℕ, m ≤ 10 → ∀ (x : Peak.Point m 3) (t : ℝ),
    (x,t) ∈ Lens m a b → ∀ u, Peak.Slice x t u → Peak.objective x t u ≤ 4

theorem Charges.test_iff (hc : Charges) (ha : Early.Window a b) :
    Twin.bestConstant 3 = 4 ↔ Test a b := by
  constructor
  · intro h m hm x t hx u hu
    refine (Peak.value_eq Early.h3 hx.1 (ha.time.trans_le hx.2.1.1) hu).symm.trans_le ?_
    exact (scores_upper ha.time (mem_scores hm hx)).trans_eq h
  intro hh
  have hl := scores_upper ha.time (four_mem a b)
  refine le_antisymm ?_ hl
  by_contra! h
  obtain ⟨m,hm,x,t,u,hx,hu,he⟩ := hc.attained ha h
  exact h.not_ge (he ▸ hh m hm x t hx u hu)

theorem Charges.original_iff (hc : Charges) (ha : Early.Window a b) :
    (∀ f : ℝ → Space 3 → ℝ, testData f → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (Real.exp (2*t)-1) * Paper.production (f t) ≤ 4) ↔
        Test a b := by
  have h := real_iff Early.h3
  unfold Cap at h
  norm_num at h
  exact h.symm.trans (hc.test_iff ha)

#print axioms Charges.original_maximum
#print axioms Charges.attained
#print axioms Charges.original_iff

end Prompt

end Dual

end
end Landau.Sharp
