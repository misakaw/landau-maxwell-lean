module
public import Sharp.Lift29HotPass
public import Sharp.Lift29HotVariance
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

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

variable {M' : ℝ → Space d} {W V : ℝ → Form d} {F : ℝ → Scalar d}

def reserve (ν : Curve d) (W : ℝ → Form d) (z : Space d) (l t : ℝ)
    (f : Scalar d) :=
  (1/l)*(∫ x, (f x)^2 ∂ν t) + 2*W t f + l*(t*varianceRate z)

theorem Equation.capacity (h : Equation W M' ν k (fun _ => z) 0 T) (hd : 2 ≤ d)
    (hν : Law M' ν) (hp : ∀ t, 0 ≤ t → IsProbabilityMeasure (ν t))
    (hm : ∀ t ∈ Ioc 0 T, ∀ i, 0 ≤ M' t i)
    (hM : ∀ i, ContinuousOn (fun t => M' t i) (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    Capacity (ν t) (W t) (t*varianceRate z) := by
  intro n f hf l hl
  apply homogeneous hM ht hf (fun r g => 0 ≤ reserve ν W z l r g)
  · intro g _
    simp only [reserve,h.start,LinearMap.zero_apply,mul_zero,zero_mul,add_zero]
    exact mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg (g x))
  intro a b ha hab hb F hF h₀
  obtain ⟨hc,hd'⟩ := h.pass ha hb hF
  have hs : Icc a b ⊆ Ici 0 := fun _ hx => ha.trans hx.1
  refine h₀.trans (Scheme.rise (f:=fun s => reserve ν W z l s (F s)) hab ?_ ?_)
  · have ht' : ContinuousOn (fun s => ∫ x, F s x ^ 2 ∂ν s) (Icc a b) :=
      fun r hr => (hF.2 r hr).sq.mean_cont hν hs hr
    exact ((continuousOn_const.mul ht').add (continuousOn_const.mul hc)).add
      (continuousOn_const.mul (continuousOn_id.mul continuousOn_const))
  intro s hr
  have hv := Ioo_subset_Icc_self hr
  have hu : s ∈ Ioc 0 T := ⟨ha.trans_lt hr.1,hr.2.le.trans hb⟩
  have hh := twice_form hF hv
  have hk := (hh.integrate hν hs hv hu.1).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hy := ((hk.const_mul (1/l)).add ((hd' s hr).const_mul 2)).add
    (((hasDerivAt_id' s).mul_const (varianceRate z)).const_mul l)
  rw [one_mul] at hy
  have := hp s hu.1.le
  exact ⟨_,hy,variance_bound hd (hm s hu) k z hl (F s)
    (hν.integrable hh.poly.choose_spec _ hu.1.le)
    (hν.integrable (twist_poly k z (hF.1 s)) _ hu.1.le)⟩

#print axioms Equation.capacity

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
