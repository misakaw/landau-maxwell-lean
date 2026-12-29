module
public import Sharp.Glide29Approx
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Glide
variable {d : ℕ}

open Landau.Velocity.LocalLimit
variable {f g b a p q : Space d → ℝ} {c h t K : ℝ} {k : Fin d}
variable {z : Space d → ℝ} {r s L M C A : ℝ}
variable {F P : ℕ → Space d → ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Velocity.Atom Landau.Angular
variable {u : Space d → ℝ} {W : Hot.Form d} {V : ℕ → ℝ}

theorem approx_score [IsProbabilityMeasure (law u)] (h : Tails (law u))
    (hd : Detect (law u)) (hu : ContDiff ℝ ∞ u) (hw : Hot.Represented W (law u))
    (hm : ∀ i, MemLp (X i u) 2 (law u))
    (k : Fin d) (a : ℝ) (hr : 0 < r) :
    ∃ n z, Poly n z ∧ Bound (loss (densityOf u) (D k u) z) r ∧
      |a*W z-a*W (D k u)| ≤ r := by
  obtain ⟨E,hE⟩ := hw
  obtain ⟨G,hG,hc⟩ := mem_closure_iff_seq_limit.mp (h.closure hd hu hm)
  have ha : Continuous (fun U : Bundle (law u) => U (.inl k)) := PiLp.continuous_apply _ _ _
  have hp := (ha.tendsto _).comp hc
  let P := (hm (.inl k)).toLp (D k u)
  have hg : Tendsto (fun n => G n (.inl k)) atTop (𝓝 P) := hp
  have h₁ : Tendsto (fun n => ‖P-G n (.inl k)‖^2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=P)).sub hg).norm.pow 2
  have h₂ : Tendsto (fun n => |a*E (G n (.inl k))-a*E P|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((((E.continuous.tendsto _).comp hg).const_mul a).sub_const (a*E P)).abs
  obtain ⟨m,hl,hr'⟩ := ((h₁.eventually (gt_mem_nhds hr)).and
    (h₂.eventually (gt_mem_nhds hr))).exists
  obtain ⟨n,f,hf,he⟩ := (show ∃ n f, Poly n f ∧ ∀ c, ⇑(G m c) =ᵐ[law u] X c f from hG m)
  have hq := h.lp (hf.dx k)
  have eq : G m (.inl k) = hq.toLp _ :=
    Lp.ext ((he (.inl k)).trans hq.coeFn_toLp.symm)
  rw [eq] at hl hr'
  refine ⟨n,D k f,hf.dx k,loss_of_norm hu (hm (.inl k)) hq hl.le,?_⟩
  rw [hE _ hq,hE (D k u) (hm (.inl k))]
  exact hr'.le

theorem Strong.of_poly [IsProbabilityMeasure (law u)] (a : ℝ)
    (h : Strong k F P (densityOf u) (D k u) c L)
    (ht : Tails (law u)) (hd : Detect (law u)) (hu : ContDiff ℝ ∞ u)
    (hw : Hot.Represented W (law u)) (hm : ∀ i, MemLp (X i u) 2 (law u))
    (hC : 0 ≤ C)
    (hz : ∀ {n z}, Poly n z → Test F P V C z (a*W z)) :
    Tendsto V atTop (𝓝 (a*W (D k u))) := by
  apply h.action hC
  intro r hr
  obtain ⟨n,z,hp,he,hb⟩ := approx_score ht hd hu hw hm k a hr
  exact ⟨z,_,he,hb,hz hp⟩

#print axioms Strong.of_poly

end Glide
end
end Landau.Sharp
