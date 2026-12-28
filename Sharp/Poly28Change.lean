module
public import Sharp.Poly28Generator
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

variable {M : Space d} {S : Set ℝ} {F G : ℝ → Scalar d}

/-- The time derivative plus the backward generator of a time-dependent
polynomial. This records the integrand in the weak balance. -/
def Change (M : Space d) (S : Set ℝ) (t : ℝ) (F : ℝ → Scalar d) (g : Scalar d) :=
  ∃ f, Jet S t F f ∧ ∀ x, f x + Velocity.backward M (F t) x = g x

theorem Change.poly (h : Change M S t F f) : ∃ n, Poly n f := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨n,hn⟩ := hu.dot
  obtain ⟨m,hm⟩ := hu.poly t
  rw [← (funext he : (fun x => u x + Velocity.backward M (F t) x) = f)]
  exact ⟨max n m,(hn.mono (le_max_left _ _)).add ((hm.backward _).mono (le_max_right _ _))⟩

theorem Change.sub (h : Change M S t F f) (k : Change M S t G g) :
    Change M S t (fun s x => F s x - G s x) (fun x => f x - g x) := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hj⟩ := k
  refine ⟨_,hu.sub hv,fun x => ?_⟩
  rw [backward_sub M (hu.poly t).choose_spec (hv.poly t).choose_spec]
  linear_combination he x - hj x

theorem Change.scale {c : ℝ → ℝ} (h : Change M S t F f)
    (hc : HasDerivWithinAt c a S t) :
    Change M S t (fun s x => c s * F s x) (fun x => a * F t x + c t * f x) := by
  obtain ⟨u,hu,he⟩ := h
  refine ⟨_,hu.scale hc,fun x => ?_⟩
  rw [backward_scale M (hu.poly t).choose_spec]
  linear_combination c t * he x

theorem Change.sum {ι : Type*} [Fintype ι] {F : ι → ℝ → Scalar d}
    {f : ι → Scalar d} (h : ∀ i, Change M S t (F i) (f i)) :
    Change M S t (fun s v => ∑ i, F i s v) (fun v => ∑ i, f i v) := by
  choose u hu he using h
  choose k hk using fun i => (hu i).poly t
  let n := ∑ i, k i
  have hn (i : ι) : Poly n (F i t) :=
    (hk i).mono (Finset.single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  refine ⟨_,Jet.sum (F:=F) (f:=u) Finset.univ (fun i _ => hu i),fun v => ?_⟩
  rw [backward_total M (F:=fun i => F i t) _ hn,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => he i v

theorem Change.integrate {A : ℝ → Space d} (h : Change (A t) S t F f)
    (hl : Law A ν) (hs : S ⊆ Ici 0) (ht : t ∈ S) (hp : 0 < t) :
    HasDerivWithinAt (fun s => ∫ v, F s v ∂ν s) (∫ v, f v ∂ν t) S t := by
  obtain ⟨u,hu,he⟩ := h
  apply (hu.mean_diff hl hs ht hp).congr_deriv
  rw [← integral_add (hu.dot_integrable hl hp.le)
    (hl.integrable ((hu.poly t).choose_spec.backward _) _ hp.le)]
  exact integral_congr_ae (ae_of_all _ he)

#print axioms Change.sum
#print axioms Change.integrate

end Dual

end
end Landau.Sharp
