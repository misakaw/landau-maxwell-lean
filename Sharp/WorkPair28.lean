module
public import Sharp.WorkMotion28
public import Sharp.WorkFatou28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Work

variable {M : ℝ → Fin d → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}


variable {V : Ω → Space d} {W : ℝ → Ω → Space d}
  {p : Ω → ℝ} {q : ℝ → Ω → ℝ} {C : ℝ}

/-- A family of observed scalar scores. Continuity is only tested along
convergent velocities, and the bound is in mean square. -/
structure Observed (P : Measure Ω) (V : Ω → Space d) (W : ℝ → Ω → Space d)
    (p : Ω → ℝ) (q : ℝ → Ω → ℝ) (C : ℝ) : Prop where
  base : MemLp p 2 P
  bound : ∀ᶠ h in 𝓝[≠] (0:ℝ), MemLp (q h) 2 P ∧ (∫ w, (q h w)^2 ∂P) ≤ C
  point : ∀ w : Ω, ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝[≠] (0:ℝ)) →
    Tendsto (fun n => W (r n) w) atTop (𝓝 (V w)) →
    Tendsto (fun n => q (r n) w) atTop (𝓝 (p w))

theorem Observed.neg (h : Observed P V W p q C) :
    Observed P V W (fun w => -p w) (fun r w => -q r w) C where
  base := h.base.neg
  bound := by
    filter_upwards [h.bound] with r hr
    exact ⟨hr.1.neg,by simpa only [neg_sq] using hr.2⟩
  point := fun w r hr hw => (h.point w r hr hw).neg

variable [IsFiniteMeasure P]

theorem Observed.upper (h : Observed P V W p q C) (hv : Vel P V W) (i : Fin d)
    {K : ℝ} (hK : (∫ z, p z * V z i ∂P) < K) :
    ∀ᶠ r in 𝓝[≠] (0:ℝ), (∫ z, q r z * W r z i ∂P) < K := by
  by_contra hn
  obtain ⟨r,hr,hu⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp hn).and_eventually (h.bound.and hv.2.1))
  obtain ⟨φ,hφ,he⟩ := (hv.in_measure.comp hr).exists_seq_tendsto_ae
  have hl := hr.comp hφ.tendsto_atTop
  have hl' : ∀ᵐ z ∂P, Tendsto (fun n => W (r (φ n)) z) atTop (𝓝 (V z)) := he
  apply (not_le_of_gt hK)
  refine pair_lower (q := fun n => q (r (φ n))) (w := fun n z => W (r (φ n)) z i)
    h.base (hv.1 i) (fun n => (hu (φ n)).2.1.1) (fun n => (hu (φ n)).2.2 i)
    ?_ ?_ (fun n => (hu (φ n)).2.1.2) ((hv.speed i).comp hl) ?_
  · exact hl'.mono fun z hz => h.point z _ hl hz
  · exact hl'.mono fun z hz => tendsto_pi_nhds.mp hz i
  · exact fun n => le_of_not_gt (hu (φ n)).1

theorem Observed.limit (h : Observed P V W p q C) (hv : Vel P V W) (i : Fin d) :
    Tendsto (fun r => ∫ z, q r z * W r z i ∂P) (𝓝[≠] (0:ℝ))
      (𝓝 (∫ z, p z * V z i ∂P)) := by
  refine tendsto_order.mpr ⟨fun K hK => ?_,fun _ hk => h.upper hv i hk⟩
  have he := h.neg.upper hv i (K := -K) (by simpa only [neg_mul,integral_neg,neg_lt_neg_iff])
  simpa only [neg_mul,integral_neg,neg_lt_neg_iff] using he

#print axioms Observed.limit

end Work

end
end Landau.Sharp
