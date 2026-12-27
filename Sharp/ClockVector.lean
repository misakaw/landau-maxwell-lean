module
public import Sharp.ClockComplete
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ → Ω → Space d} {v : ℝ}

theorem clock_diag_limit (hc : Tendsto (fun z : ℝ × ℝ =>
    ∫ p, clockDot (W z.1 p) (W z.2 p) ∂P) clockFilter (𝓝 v)) :
    Tendsto (fun h => ∫ p, r2 (W h p) ∂P) (𝓝[≠] (0:ℝ)) (𝓝 v) := by
  have hu : Tendsto (fun x : ℝ => (x,x)) (𝓝[≠] (0:ℝ)) clockFilter :=
    tendsto_id.prodMk tendsto_id
  simpa only [Function.comp_def,clockDot_self] using hc.comp hu

theorem clock_sum_sq {Y : Ω → Space d} (hm : ∀ i, MemLp (fun p => Y p i) 2 P) :
    Mean P (speedSq P Y) (fun p => r2 (Y p)) := by
  exact ⟨integrable_finsetSum _ fun i _ => (hm i).integrable_sq,
    integral_finsetSum _ fun i _ => (hm i).integrable_sq⟩

theorem clock_square_cauchy
    (hm : ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ i, MemLp (fun p => W h p i) 2 P)
    (hc : Tendsto (fun z : ℝ × ℝ =>
      ∫ p, clockDot (W z.1 p) (W z.2 p) ∂P) clockFilter (𝓝 v)) :
    Tendsto (fun z : ℝ × ℝ => ∫ p, r2 (W z.1 p - W z.2 p) ∂P) clockFilter (𝓝 0) := by
  have hl := clock_diag_limit hc
  let l := 𝓝[≠] (0:ℝ)
  have hu := ((hl.comp (tendsto_fst (g := l))).add
    (hl.comp (tendsto_snd (f := l)))).sub (hc.const_mul 2)
  rw [show v+v-2*v = 0 by ring] at hu
  refine hu.congr' ?_
  filter_upwards [hm.prod_mk hm] with z hz
  have ha := (clock_sum_sq hz.1).integrable
  have hb := (clock_sum_sq hz.2).integrable
  have hk := clockDot_int hz.1 hz.2
  simp_rw [clockDot_diff]
  have hab : Integrable (fun p => r2 (W z.1 p) + r2 (W z.2 p)) P := ha.add hb
  rw [integral_sub hab (hk.const_mul 2),integral_add ha hb,integral_const_mul]
  rfl

theorem clock_vector_limit
    (hm : ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ i, MemLp (fun p => W h p i) 2 P)
    (hc : Tendsto (fun z : ℝ × ℝ =>
      ∫ p, clockDot (W z.1 p) (W z.2 p) ∂P) clockFilter (𝓝 v)) :
    ∃ V : Ω → Space d, (∀ i, MemLp (fun p => V p i) 2 P) ∧
      (∀ i, Tendsto (fun h => ∫ p, (W h p i - V p i)^2 ∂P) (𝓝[≠] (0:ℝ)) (𝓝 0)) ∧
        speedSq P V = v := by
  have hg := clock_square_cauchy hm hc
  have hmi (i : Fin d) := hm.mono (fun _ h => h i)
  have hci (i : Fin d) : Tendsto (fun z : ℝ × ℝ =>
      ∫ p, (W z.1 p i-W z.2 p i)^2 ∂P) clockFilter (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _))
      ?_ hg
    unfold clockFilter
    filter_upwards [hm.prod_mk hm] with z hz
    have hm' (j : Fin d) : MemLp (fun p => (W z.1 p - W z.2 p) j) 2 P :=
      (hz.1 j).sub (hz.2 j)
    exact integral_mono (hm' i).integrable_sq
      (clock_sum_sq (Y := fun p => W z.1 p - W z.2 p) hm').integrable
      fun p => coord_sq (W z.1 p - W z.2 p) i
  choose V hv he using fun i => clockLp_complete (W := fun h p => W h p i) (hmi i) (hci i)
  refine ⟨fun p i => V i p,hv,he,?_⟩
  have ht := tendsto_finsetSum Finset.univ (fun i _ =>
    scalar_speed_limit (w := fun h p => W h p i) (hv i) (hmi i) (he i))
  refine tendsto_nhds_unique ht ?_
  refine (clock_diag_limit hc).congr' ?_
  filter_upwards [hm] with h hh
  exact (clock_sum_sq hh).value

#print axioms clock_vector_limit

end
end Landau.Sharp
