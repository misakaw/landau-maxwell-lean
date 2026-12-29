module
public import Sharp.March29Converge
public import Sharp.March29Adjoint
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace March
variable {d : ℕ}

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {T t : ℝ}
variable {ι : Type*} [Fintype ι] (B : Module.Basis ι ℝ V)
variable {A : ℝ → Module.End ℝ V}
variable {r : ℕ → Grid T} {X : ℕ → ℕ → V →ₗ[ℝ] ℝ}
  {F : ℝ → V →ₗ[ℝ] ℝ}

def Weak (r : ℕ → Grid T) (A : ℝ → Module.End ℝ V)
    (X : ℕ → ℕ → V →ₗ[ℝ] ℝ) : Prop :=
  ∀ v ε, 0 < ε → ∀ᶠ n in atTop, ∀ i, i < (r n).size →
    |X n (i+1) v-X n i v-(r n).dt i*X n i (A ((r n).time i) v)| ≤ ε*(r n).dt i

theorem Weak.coord (h : Weak r A X) :
    Consistent r (fun t => adjoint B (A t)) (fun n i => values B (X n i)) := by
  intro ε he
  have hx : ∀ᶠ n in atTop, ∀ j : ι, ∀ i, i < (r n).size →
      |X n (i+1) (B j)-X n i (B j)-(r n).dt i*X n i (A ((r n).time i) (B j))| ≤
        ε*(r n).dt i :=
    eventually_all.mpr fun j => h (B j) ε he
  filter_upwards [hx] with n hn
  intro i hi
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg he.le ((r n).nonneg hi))).2 fun j => ?_
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,adjoint_values,Real.norm_eq_abs]
  exact hn j i hi

include B in
theorem Weak.limit_basis (h : Weak r A X) (hr : Fine r)
    (ha : Regular T A)
    (hf : ∀ v, ContinuousOn (fun t => F t v) (Icc 0 T))
    (hd : ∀ v t, t ∈ Ioc 0 T → HasDerivAt (fun u => F u v) (F t (A t v)) t)
    (hi : ∀ᶠ n in atTop, X n 0 = F 0) (v : V) :
    Tendsto (fun n => X n (r n).size v) atTop (𝓝 (F T v)) := by
  have hc : ContinuousOn (fun t => values B (F t)) (Icc 0 T) :=
    continuousOn_pi.mpr fun i => hf (B i)
  have hu (t) (ht : t ∈ Ioc 0 T) : HasDerivAt (fun u => values B (F u))
      (adjoint B (A t) (values B (F t))) t := by
    refine hasDerivAt_pi.mpr fun i => ?_
    rw [adjoint_values]
    exact hd (B i) _ ht
  have hs := converge hr (ha.cont B) hc hu
    (hi.mono fun n hn => congrArg (values B) hn) (h.coord B)
  have hh := tendsto_finsetSum Finset.univ fun i _ =>
    (tendsto_pi_nhds.mp hs i).const_mul (B.equivFun v i)
  simpa only [expansion] using hh

#print axioms Weak.limit_basis

end March
end
end Landau.Sharp
