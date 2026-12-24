module

public import SemanticAudit.Current
public import SemanticAudit.Direct
public import SemanticAudit.Average
public import SemanticAudit.Identification

@[expose] public section

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {d : ℕ} {h : V d → ℝ}

/-- At a smooth positive finite-dissipation slice, the original current kernel
is integrable in its second velocity variable for every fixed first velocity. -/
theorem current_integrable (hd : 2 ≤ d) (ha : Admissible h) (hp : ∀ v, 0 < h v)
    (hs : ContDiff ℝ ∞ h) (hf : Dcl h ≠ ⊤) (i : Fin d) (v : V d) :
    Integrable (currentTerm h i v) := by
  let p : V d → V d := fun x j => derivAt j (fun y => Real.log (h y)) x
  have hc : ClassicalScore h p := ClassicalScore.smooth_score hp hs
  have hDfin : classicalD h p ≠ ⊤ := by
    intro he
    apply hf
    rw [← ClassicalScore.equality hd ha hc]
    exact he
  have hcontrol := ClassicalScore.differential_control hd ha hc hDfin
  let u : V d → ℝ := fun x => Real.sqrt (h x)
  have hsu : ContDiff ℝ ∞ u := by
    dsimp [u]
    exact hs.sqrt (fun x => (hp x).ne')
  have hsq : h = fun x => u x * u x := by
    funext x
    dsimp [u]
    simpa only [pow_two] using (Real.sq_sqrt (hp x).le).symm
  have hdu (j : Fin d) (x : V d) :
      derivAt j h x = 2 * u x * derivAt j u x := by
    rw [hsq]
    change derivAt j (u*u) x = _
    rw [Spatial.d_mul (hsu.of_le (by norm_num)) (hsu.of_le (by norm_num)) j x]
    ring

  have hshift (j : Fin d) : Integrable (fun w => (v j-w j)^2 * h w) := by
    have hfirst := (ha.moments j j).1
    have hsecond := (ha.moments j j).2
    have hconst : Integrable (fun w : V d => (v j)^2 * h w) :=
      ha.2.1.const_mul ((v j)^2)
    have hlin : Integrable (fun w : V d => (2*v j) * (w j * h w)) :=
      hfirst.const_mul (2*v j)
    convert (hconst.sub hlin).add hsecond using 1
    ext w
    dsimp
    ring
  have hweight (j : Fin d) : MemLp (fun w => (v j-w j) * u w) 2 volume := by
    have hcont : Continuous (fun w => (v j-w j) * u w) :=
      (continuous_const.sub (continuous_apply j)).mul hsu.continuous
    apply (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2
    convert hshift j using 1
    ext w
    dsimp [u]
    rw [mul_pow, Real.sq_sqrt (hp w).le]
  have hrootCoord (j : Fin d) : MemLp (fun x => derivAt j u x) 2 volume := by
    have he : (fun x => rootField h p x j) = (fun x => derivAt j u x) := by
      funext x
      exact (congrFun (hc.root_deriv j) x).symm
    have hm : MemLp (fun x => rootField h p x j) 2 volume := by
      change MemLp (fun x => fieldComponent (rootField h p) (.inl j) x) 2 volume
      exact hcontrol.2 (.inl j)
    simpa only [he] using hm
  have hrot (j : Fin d) : MemLp
      (fun w => (v j-w j) * derivAt i u w - (v i-w i) * derivAt j u w)
      2 volume := by
    have hbase : MemLp (fun w => w i * derivAt j u w - w j * derivAt i u w)
        2 volume := by
      have heq : (fun w => fieldComponent (rootField h p) (.inr (i,j)) w) =
          (fun w => w i * derivAt j u w - w j * derivAt i u w) := by
        funext w
        simp only [fieldComponent, channelField, skewField]
        rw [show rootField h p w i = derivAt i u w from
            (congrFun (hc.root_deriv i) w).symm,
          show rootField h p w j = derivAt j u w from
            (congrFun (hc.root_deriv j) w).symm]
      have hm := hcontrol.2 (.inr (i,j))
      simpa only [heq] using hm
    have hconst : MemLp (fun w => v j * derivAt i u w - v i * derivAt j u w)
        2 volume := by
      have hleft : MemLp (fun w => v j * derivAt i u w) 2 volume := by
        simpa only [mul_comm] using (hrootCoord i).const_mul (v j)
      have hright : MemLp (fun w => v i * derivAt j u w) 2 volume := by
        simpa only [mul_comm] using (hrootCoord j).const_mul (v i)
      exact hleft.sub hright
    have heq : (fun w => (v j-w j) * derivAt i u w - (v i-w i) * derivAt j u w) =
        (fun w => (v j * derivAt i u w - v i * derivAt j u w) +
          (w i * derivAt j u w - w j * derivAt i u w)) := by
      funext w
      ring
    rw [heq]
    exact hconst.add hbase
  have hprod (j : Fin d) : Integrable
      (fun w => ((v j-w j) * u w) *
        ((v j-w j) * derivAt i u w - (v i-w i) * derivAt j u w)) :=
    (hweight j).integrable_mul (hrot j)
  have hsum_id (w : V d) :
      (∑ j, a (v-w) i j * derivAt j h w) =
        (2 / (d-1 : ℝ)) *
          ∑ j, (v j-w j) * u w *
            ((v j-w j) * derivAt i u w - (v i-w i) * derivAt j u w) := by
    have hdg : (∑ j : Fin d, lengthSq (v-w) * (if i = j then (1:ℝ) else 0) *
        derivAt j h w) = ∑ j, (v-w) j * (v-w) j * derivAt i h w := by
      simp [lengthSq, ← Finset.sum_mul, mul_ite]
    conv_lhs =>
      simp only [a, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib, hdg]
    rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hdu,Pi.sub_apply]
    ring
  have hgrad : Integrable (fun w => ∑ j, a (v-w) i j * derivAt j h w) := by
    have hprodSum : Integrable (fun w => ∑ j,
        ((v j-w j) * u w) *
          ((v j-w j) * derivAt i u w - (v i-w i) * derivAt j u w)) :=
      integrable_finsetSum Finset.univ (fun j _ => hprod j)
    have hscaled := hprodSum.const_mul (2 / (d-1 : ℝ))
    exact hscaled.congr (ae_of_all _ fun w => (hsum_id w).symm)
  have hfirst : Integrable (fun w => ∑ j,
      derivAt j h v * (a (v-w) i j * h w)) :=
    integrable_finsetSum Finset.univ (fun j _ =>
      (adiff_integrable ha i j v).const_mul (derivAt j h v))
  have hcurrent : (fun w => currentTerm h i v w) =
      (fun w => (∑ j, derivAt j h v * (a (v-w) i j * h w)) -
        h v * (∑ j, a (v-w) i j * derivAt j h w)) := by
    have hs1 : ContDiff ℝ 1 h := hs.of_le (by norm_num)
    funext w
    simp only [currentTerm, FluxCheck.pair_formula hs1]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change Integrable (fun w => currentTerm h i v w) volume
  rw [hcurrent]
  exact hfirst.sub (hgrad.const_mul (h v))

end
end Article
