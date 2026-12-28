module
public import Sharp.Arc28Sample
public import Sharp.Arc28Transfer
public import Sharp.Arc28Targets
public import Sharp.TiltMixed28Limit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open TiltMixed PlaneHeat

theorem moving {N : ℕ → ℕ} {X : ℕ → ℝ} (hn : Tendsto N atTop atTop)
    (hu : ∀ n, X n ∈ Ioc (0:ℝ) (3/25)) (hx : x ∈ Ioc (0:ℝ) (3/25))
    (ht : Tendsto X atTop (𝓝 x)) (hy : y ∈ Icc (0:ℝ) (3/5)) :
    Tendsto (fun n => endMeans (N n) y (X n)) atTop
      (𝓝 (extracts (rootQ x) y (solution (rootQ x)))) := by
  have hr (n : ℕ) := root_range (hu n) hy
  have hh : Tendsto (fun n => rootQ (X n)) atTop (𝓝 (rootQ x)) :=
    (show Continuous rootQ by unfold rootQ; fun_prop).continuousAt.tendsto.comp ht
  have hc := convergence_end hn (Eventually.of_forall fun n => (hr n).clock_domain) hh
  apply tendsto_pi_nhds.mpr
  intro i
  simp_rw [fun n => endMeans_eq (hr n) (N n)]
  exact (extracts_continuous (root_range hx hy) _ i).tendsto.comp (hh.prodMk_nhds hc)

theorem converges (ha : 0 < a) (hx : x ≤ 3/25) (hy : y ∈ Icc (0:ℝ) (3/5)) :
    Converges (fun n => endMeans (n+1) y) a x y := by
  intro φ hφ X r hu hr ht
  have hi : r ∈ Ioc (0:ℝ) (3/25) := ⟨ha.trans_le hr.1,hr.2.trans hx⟩
  have hn : Tendsto (fun n => φ n+1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hφ
  refine ⟨_,moving hn (fun n => ⟨ha.trans (hu n).1,(hu n).2.le.trans hx⟩) hi ht hy,?_⟩
  have hh := targets (root_range hi hy)
  rw [loss_root hi.2,rootQ_sq hi.2] at hh
  exact hh

#print axioms moving
#print axioms converges

end Arc

end
end Landau.Sharp
