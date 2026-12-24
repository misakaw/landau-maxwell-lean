module

public import Landau.AngularDivergence

@[expose] public section

/-!
# Equation (8) on the actual velocity space

No sphere, angular chart, Bochner identity, or divergence identity is
assumed here. The only input besides dimension is a regular probability
density, in logarithmic coordinates as in Section 2.
-/

namespace Landau.Velocity
open MeasureTheory Angular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {d : ℕ} {u : Space d → ℝ}

section Summation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem mem_half {F : Fin d → Fin d → Ω → ℝ} (h : ∀ i j, MemLp (F i j) 2 μ) :
    MemLp (fun x => half (fun i j => F i j x)) 2 μ := by
  have h₁ := memLp_finsetSum Finset.univ (f := fun i x => ∑ j, F i j x)
    (fun i _ => memLp_finsetSum Finset.univ (f := F i) fun j _ => h i j)
  simp only [half,div_eq_mul_inv]
  exact h₁.mul_const _

theorem int_half {F : Fin d → Fin d → Ω → ℝ} (h : ∀ i j, Integrable (F i j) μ) :
    Integrable (fun x => half (fun i j => F i j x)) μ :=
  (integrable_finsetSum Finset.univ (f := fun i x => ∑ j, F i j x)
    (fun i _ => integrable_finsetSum Finset.univ (f := F i) fun j _ => h i j)).div_const 2

theorem mean_half {F : Fin d → Fin d → Ω → ℝ} {A : Arr d}
    (h : ∀ i j, Mean μ (A i j) (F i j)) :
    Mean μ (half A) (fun x => half (fun i j => F i j x)) := by
  refine ⟨int_half fun i j => (h i j).integrable, ?_⟩
  unfold half
  rw [integral_div, integral_finsetSum _ (f := fun i x => ∑ j, F i j x)
    (fun i _ => integrable_finsetSum _ (f := F i) fun j _ => (h i j).integrable)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (f := F i) (fun j _ => (h i j).integrable)]
  exact Finset.sum_congr rfl fun j _ => (h i j).value

end Summation

namespace Rotation

def vMean (u : Space d → ℝ) := half (fun i j => energy u (rot i j u))
def nMean (u : Space d → ℝ) :=
  half (fun k l => half (fun i j => energy u (rot i j (rot k l u))))

variable (h : Regular u)
include h

theorem mean_V : Mean (law u) (vMean u) (V u) :=
  mean_half (fun i j => mean_energy (h.spin i j))

theorem mean_N : Mean (law u) (nMean u) (N u) :=
  mean_half (fun k l => mean_half (fun i j => mean_energy (h.second i j k l)))

variable [IsProbabilityMeasure (law u)]

theorem mem_V : MemLp (V u) 2 (law u) := mem_half (fun i j => h.F_sq i j)

omit [IsProbabilityMeasure (law u)] in
theorem mem_T : MemLp (T u) 2 (law u) := mem_half (fun i j => h.second i j i j)

theorem int_Y : Integrable (Y u) (law u) := by
  have he : Y u = fun x => half (fun k l => half (fun i j =>
      (rot k l u x * rot i j u x) * rot i j (rot k l u) x)) := by
    funext x
    unfold Y
    simp only [mul_assoc,half_mul]
  rw [he]
  exact int_half fun k l => int_half fun i j =>
    (h.FF k l i j).integrable_mul (h.second i j k l)

theorem jet_finite (hd : 0 < d) : FiniteJet (law u) (sphereJet hd u) := by
  have hv := mem_V h
  have ht := mem_T h
  have he (x : Space d) := jet_equalities x hd h.smooth
  have h₁ (x : Space d) := (he x).1
  have h₂ (x : Space d) := (he x).2.1
  have h₃ (x : Space d) : (sphereJet hd u x).B =
      N u x - ((d:ℝ)-1-1)*V u x := by
    rw [← h₁ x,← (he x).2.2.1]
    ring
  have h₄ (x : Space d) := (he x).2.2.2
  constructor
  · simp_rw [h₃]
    exact (mean_N h).integrable.sub' ((mean_V h).integrable.const_mul _)
  · simp_rw [h₁]
    exact (mean_V h).integrable
  · simp_rw [h₁]
    exact (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  · simp_rw [h₂]
    exact (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mp ht
  · simp_rw [h₁,h₂]
    exact ht.integrable_mul hv
  · simp_rw [h₄]
    exact int_Y h

theorem jet_divergences (hd : 0 < d) :
    Divergences (law u) (sphereJet hd u) ((d:ℝ)-1) := by
  have hj := jet_finite h hd
  have he (x : Space d) := jet_equalities x hd h.smooth
  constructor
  · refine Cancel.integral ?_ h.smooth ((hj.y.add (hj.t.const_mul 2)).add hj.r)
    apply (cubic h.smooth).congr
    intro x
    rw [(he x).1,(he x).2.1,(he x).2.2.2]
  · refine Cancel.integral ?_ h.smooth
      ((((hj.b.add (hj.v.const_mul _)).sub hj.c).add hj.t).sub hj.y)
    apply (second h.smooth).congr
    intro x
    rw [(he x).2.2.1,(he x).1,(he x).2.1,(he x).2.2.2]

theorem represent (hd : 0 < d) :
    (averages (law u) (sphereJet hd u)).V = vMean u ∧
    (averages (law u) (sphereJet hd u)).B + ((d:ℝ)-1-1) *
      (averages (law u) (sphereJet hd u)).V = nMean u := by
  have hj := jet_finite h hd
  have he (x : Space d) := jet_equalities x hd h.smooth
  constructor
  · refine Eq.trans ?_ (mean_V h).value
    exact integral_congr_ae (ae_of_all _ fun x => (he x).1)
  · dsimp only [averages]
    rw [← integral_const_mul,← integral_add hj.b (hj.v.const_mul _)]
    exact (integral_congr_ae (ae_of_all _ fun x => (he x).2.2.1)).trans (mean_N h).value

/-- The actual normalized rotational energies (8). -/
theorem spherical_estimate (hd : 3 ≤ d) :
    2*(vMean u / ((d:ℝ)-1)) + Coordinate.k ((d:ℝ)-1)*(vMean u / ((d:ℝ)-1))^2 ≤
      2/((d:ℝ)-1)^2 * nMean u := by
  have hp : 0 < d := by omega
  have hd' : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  have hs := integrated_dissipation (jet_finite h hp)
    (ae_of_all _ fun x => (sphere_frame hp h.smooth x).toTangent)
    rfl (by linarith) (jet_divergences h hp)
  unfold Moments.K Moments.J at hs
  rwa [(represent h hp).2,(represent h hp).1] at hs
end Rotation
end
end Landau.Velocity
