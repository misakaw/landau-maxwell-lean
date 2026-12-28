module
public import Sharp.Vicinity28Adj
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

namespace Vicinity

open Turn

variable {ρ : ℕ → Measure (Space d)} {T : ℕ → ℝ} {k : Fin d} {ε : ℝ}

theorem uniform (hd : 2 ≤ d) (h : Along ρ atTop μ) (hk : AxialData μ k)
    (p : Space d) (hT : Tendsto T atTop (𝓝 t)) (hb : ∀ n, T n ≤ b) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Ioc 0 (T n), due (ρ n) k p (T n) s <
      mainCost μ k p (T n) s + ε := by
  by_contra hh
  have hf : ∃ᶠ n in atTop, ∃ s ∈ Ioc 0 (T n), mainCost μ k p (T n) s + ε ≤
      due (ρ n) k p (T n) s := by
    simp only [Filter.Frequently,not_exists,not_and,not_le]
    exact hh
  obtain ⟨φ,hφ,hv⟩ := exists_seq_forall_of_frequently hf
  choose S hS he' using hv
  have ha (n : ℕ) : S n ∈ Icc 0 b := ⟨(hS n).1.le,(hS n).2.trans (hb _)⟩
  obtain ⟨s,_,ψ,hψ,hl⟩ := isCompact_Icc.tendsto_subseq (x:=S) ha
  have hm := hφ.comp hψ.tendsto_atTop
  have hr := (h.comp hm).difference hd hk p hl
    (Eventually.of_forall fun n => (hS (ψ n)).1) (hT.comp hm)
  obtain ⟨n,hh⟩ := (hr.eventually (gt_mem_nhds he)).exists
  have hh' : due (ρ (φ (ψ n))) k p (T (φ (ψ n))) (S (ψ n)) -
      mainCost μ k p (T (φ (ψ n))) (S (ψ n)) < ε := hh
  linarith only [he' (ψ n),hh']

theorem approach (hd : 2 ≤ d) (hs : ∀ n, Standard (ρ n))
    (h : Standard μ) (hk : AxialData μ k)
    (hh : Tendsto (fun n => diffusivity (ρ n) k) atTop (𝓝 0)) : Along ρ atTop μ := by
  refine ⟨hs,h,fun i => ?_⟩
  have hq := order_pos hd
  have hb := hh.const_mul (order d)
  rw [mul_zero] at hb
  by_cases hi : i=k
  · subst i
    rw [show Velocity.diagonal μ k = (d:ℝ) from hk]
    have he := tendsto_const_nhds (x:=(d:ℝ)) |>.sub hb
    simp only [sub_zero,diffusivity,mul_div_cancel₀ _ hq.ne',sub_sub_cancel] at he
    exact he
  rw [hk.cold h hi]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun n => (hs n).diag_nonneg i) (fun n => cold_le hd (hs n) hi)

#print axioms uniform
#print axioms approach

end Vicinity

end Dual

end
end Landau.Sharp
