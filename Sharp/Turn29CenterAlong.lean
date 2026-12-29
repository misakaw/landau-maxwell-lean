module
public import Sharp.Turn29CenterRamp
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Turn

namespace Center
open Landau.Sharp.Dual.Turn.Frame
variable {d n : ℕ} {x z M p : Space d} {f : Scalar d} {i j k : Fin d}
  {ν : Curve d} {t s a b T r P : ℝ}

variable {H : ℝ → Space d} {B : ℝ} {F : (Fin d × Fin d) → ℝ → Scalar d}

theorem along (h : Given H ν k z T B) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hn : 2 ≤ n) (hf : ∀ w, Running H a b (source hn (fun _ => 0)) (F w))
    (p : Space d) (P r : ℝ) :
    total ν k p z P r T B a (fun w => F w a) ≤
      total ν k p z P r T B b (fun w => F w b) := by
  have hh (s : ℝ) (hs : s ∈ Icc a b) :=
    energy_change (F:=F) (M:=H s) h.dim (fun w => (hf w).2 s hs) k p z P r T
  have hu : Icc a b ⊆ Ici 0 := fun _ hs => ha.trans hs.1
  apply Scheme.rise (f:=fun s => total ν k p z P r T B s (fun w => F w s)) hab
  · intro s hs
    obtain ⟨_,hj,_⟩ := hh s hs
    exact (continuousWithinAt_id.mul continuousWithinAt_const).add (hj.mean_cont h.law hu hs)
  intro s hs
  have ht : s ∈ Ioc 0 T := ⟨ha.trans_lt hs.1,hs.2.le.trans hb⟩
  have := h.prob s ht.1.le
  have hs' := Ioo_subset_Icc_self hs
  have hg := ((hh s hs').integrate h.law hu hs' ht.1).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hv := (hasDerivAt_id' s).mul_const ((P*r)^2*(B+angular k z))
  rw [one_mul] at hv
  refine ⟨_,hv.add hg,?_⟩

  have hz : 0 ≤ ∫ x, rate k (H s) p z P r T s (fun w => F w s) x +
      (P*r)^2*(B+angular k z) ∂ν s :=
    integral_nonneg (rate_lower h.dim h.frame (h.positive s ht) ht.1.le (h.charge s ht)
      p z P r T (f:=fun w => F w s) (fun w => ((hf w).1 s).smooth))
  rw [integral_add (h.law.integrable (hh s hs').poly.choose_spec s ht.1.le)
    (integrable_const _),integral_const,probReal_univ,one_smul,add_comm] at hz
  exact hz

theorem family_bound (h : Given H ν k z T B) (ht : 0 ≤ T)
    (p : Space d) (P r : ℝ) {f : Family d} (hf : ∀ w, Poly n (f w)) :
    0 ≤ total ν k p z P r T B T f := by
  have hn : 2 ≤ max 2 n := le_max_left _ _
  refine propagate (Q:=source hn (fun _ => (0 : Space d)))
    (source_cont hn (fun _ => continuousOn_const)) ht h.continuous
    (fun s g => 0 ≤ total ν k p z P r T B s g) ?_ ?_ f
    (fun w => (hf w).mono (le_max_right _ _))
  · intro g _
    rw [total,h.initial,zero_mul,zero_add,integral_dirac]
    exact energy_start k p z P r T g
  exact fun _ _ ha hab hb _ hg h₀ => h₀.trans (along h ha hab hb hn hg p P r)

#print axioms along
#print axioms family_bound

end Center
end Turn
end Dual
end
end Landau.Sharp
