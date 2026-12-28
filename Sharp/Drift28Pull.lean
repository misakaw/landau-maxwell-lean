module
public import Sharp.Ray28Tag
public import Sharp.Energy28Limit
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

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

open scoped RealInnerProductSpace

namespace Ray

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y V : Ω → Space d}

def pulled (hY : MeasurePreserving Y P μ) (hV : ∀ i, MemLp (fun w => V w i) 2 P)
    (U : Bundle μ) :=
  ∑ i, ⟪Lp.compMeasurePreserving Y hY (U (.inl i)), (hV i).toLp _⟫

theorem continuous_pulled (hY : MeasurePreserving Y P μ)
    (hV : ∀ i, MemLp (fun w => V w i) 2 P) : Continuous (pulled hY hV) := by
  have hc : Continuous (Lp.compMeasurePreserving Y hY : Lp ℝ 2 μ → Lp ℝ 2 P) :=
    (Lp.isometry_compMeasurePreserving hY).continuous
  have h (i : Fin d) : Continuous (fun U : Bundle μ => U (.inl i)) :=
    PiLp.continuous_apply _ _ _
  exact continuous_finsetSum _ fun i _ => (hc.comp (h i)).inner continuous_const

theorem pull_lp (hY : MeasurePreserving Y P μ) (hf : MemLp f 2 μ) :
    Lp.compMeasurePreserving Y hY (hf.toLp _) =
      (hf.comp_measurePreserving hY).toLp _ := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving _ hY).trans
    ((hY.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp).trans
      (hf.comp_measurePreserving hY).coeFn_toLp.symm)

theorem pulled_strip (hY : MeasurePreserving Y P μ) (hV : ∀ i, MemLp (fun w => V w i) 2 P)
    (hf : ∀ c, MemLp (X c f) 2 μ) :
    pulled hY hV (strip hf) = workPair P f Y V := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪Lp.compMeasurePreserving Y hY ((hf (.inl i)).toLp _),_⟫ = _
  rw [pull_lp]
  exact (mean_inner ((hf (.inl i)).comp_measurePreserving hY) (hV i)).value.symm

theorem work_sub (hY : MeasurePreserving Y P μ) (hV : ∀ i, MemLp (fun w => V w i) 2 P)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf' : ∀ i, MemLp (D i f) 2 μ) (hg' : ∀ i, MemLp (D i g) 2 μ) :
    workPair P (fun x => f x - g x) Y V = workPair P f Y V - workPair P g Y V := by
  unfold workPair
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [D_sub _ _ hf hg,sub_mul]
  exact integral_sub (((hf' i).comp_measurePreserving hY).integrable_mul (hV i))
    (((hg' i).comp_measurePreserving hY).integrable_mul (hV i))

#print axioms continuous_pulled
#print axioms pulled_strip
#print axioms work_sub

end Ray

end Dual

end
end Landau.Sharp
