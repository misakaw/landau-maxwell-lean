module
public import Sharp.PeakConvex28
public import Sharp.PeakSelect28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Peak

open Landau.Velocity.Atom Landau.Dynamics

variable {m : ℕ} {A : Cloud (Fin m) d}


variable [NeZero d] {x : Point m d} {K : ℝ}

theorem exp_pos (ht : 0 < t) : 0 < Real.exp (2*t)-1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))

/-- A uniform upper bound on a left neighborhood transfers to the
limiting one-sided derivative, without any continuity assumption on the
Fisher information of the original solutions. -/
theorem transfer (hd : 2 ≤ d) (E : Experiment d) {B : ℕ → Cloud (Fin m) d}
    (hs : ∀ n, Standard (B n).start) (hu : Tendsto (fun n => code (B n)) atTop (𝓝 x))
    (ht : 0 < t) (h : ∀ᶠ a in 𝓝[<] t, ∀ᶠ n in atTop,
      ScaledD (E.pathLaw (B n).start) a ≤ K) :
    value x t ≤ K := by
  have hh := entropy_limit hd E hs hu
  have hx : Approachable x := ⟨B,hs,hu⟩
  have hdT : Tendsto (fun a => Real.exp (2*a)-1) (𝓝[<] t) (𝓝 (Real.exp (2*t)-1)) :=
    (show Continuous (fun a : ℝ => Real.exp (2*a)-1) by fun_prop).continuousWithinAt.tendsto
  have hK : Tendsto (fun a => (Real.exp (2*t)-1) * (K/(Real.exp (2*a)-1)))
      (𝓝[<] t) (𝓝 K) := by
    simpa only [Pi.div_apply,mul_div_cancel₀ _ (exp_pos ht).ne'] using
      (tendsto_const_nhds (x := K) |>.div hdT (exp_pos ht).ne').const_mul (Real.exp (2*t)-1)
  apply le_of_tendsto_of_tendsto (value_limit hd hx ht) hK
  filter_upwards [h,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)]
    with a hA hat ha
  change a < t at hat
  change 0 < a at ha
  have hB : entropyAt (lawAt x) a - entropyAt (lawAt x) t ≤
      (t-a)*(K/(Real.exp (2*a)-1)) := by
    apply le_of_tendsto ((hh a ha).sub (hh t ht))
    filter_upwards [hA] with n hn
    apply (upper_flow (E.velocity_solution (hs n) hd).1 ha hat).trans
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hat.le)
    rw [le_div_iff₀ (exp_pos ha),mul_comm]
    exact hn
  rw [quotient,div_le_iff₀ (sub_pos.mpr hat)]
  exact (mul_le_mul_of_nonneg_left hB (exp_pos ht).le).trans_eq (by ring)

theorem value_upper (hd : 2 ≤ d) (hx : Approachable x) (ht : 0 < t)
    (hk : ∀ᶠ a in 𝓝[<] t, scaledSupremum d a ≤ K) :
    value x t ≤ K := by
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  obtain ⟨B,hs,hu⟩ := hx
  apply transfer hd E hs hu ht
  filter_upwards [hk,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with a hh ha
  exact Eventually.of_forall fun n => (Small.atomic_upper E hd ha (hs n)).trans hh

theorem value_le (hd : 2 ≤ d) (hx : Approachable x) (ht : 0 < t) :
    value x t ≤ Twin.bestConstant d := by
  have hb : BddAbove (scaledSupremum d '' Ioi (0:ℝ)) := by
    refine ⟨Improved.bound d,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact Improved.all_times hd hr
  apply value_upper hd hx ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with a ha
  exact le_csSup hb ⟨a,ha,rfl⟩

#print axioms transfer
#print axioms value_le

end Peak

end
end Landau.Sharp
