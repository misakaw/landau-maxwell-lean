module
public import Sharp.Loom29Jet
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LatticeFlow

variable {f g : ℝ → ℝ} {a b c u v w : ℝ}

/-- Record two coefficients by an identity with a continuous quotient. -/
def Expansion (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∃ R : ℝ → ℝ, Continuous R ∧ R 0 = c ∧ ∀ t, f t = a + t*b + t^2*R t

namespace Expansion

theorem const (a : ℝ) : Expansion (fun _ => a) a 0 0 :=
  ⟨fun _ => 0,continuous_const,rfl,fun _ => by ring⟩

theorem plain (a b c : ℝ) : Expansion (fun t => a+t*b+t^2*c) a b c :=
  ⟨fun _ => c,continuous_const,rfl,fun _ => rfl⟩

theorem add (hf : Expansion f a b c) (hg : Expansion g u v w) :
    Expansion (fun t => f t+g t) (a+u) (b+v) (c+w) := by
  obtain ⟨R,hr,rfl,h⟩ := hf
  obtain ⟨P,hp,rfl,k⟩ := hg
  exact ⟨fun t => R t+P t,hr.add hp,rfl,fun t => by simp only [h,k]; ring⟩

theorem mul (hf : Expansion f a b c) (hg : Expansion g u v w) :
    Expansion (fun t => f t*g t) (a*u) (b*u+a*v) (c*u+b*v+a*w) := by
  obtain ⟨R,hr,rfl,h⟩ := hf
  obtain ⟨P,hp,rfl,k⟩ := hg
  refine ⟨fun t => R t*u+(b+t*R t)*v+(a+t*b+t^2*R t)*P t,by fun_prop,by ring,?_⟩
  intro t
  simp only [h,k]
  ring

theorem scale (hf : Expansion f a b c) (r : ℝ) :
    Expansion (fun t => r*f t) (r*a) (r*b) (r*c) := by
  simpa only [zero_mul,zero_add] using (const r).mul hf

theorem sum {ι : Type*} {F : ι → ℝ → ℝ} {A B C : ι → ℝ} (s : Finset ι)
    (h : ∀ i, Expansion (F i) (A i) (B i) (C i)) :
    Expansion (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, A i) (∑ i ∈ s, B i) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem second (hf : Expansion f a b c) (hg : Expansion f a v w) : c = w := by
  obtain ⟨R,hr,rfl,h⟩ := hf
  obtain ⟨P,hp,rfl,k⟩ := hg
  have hh : (fun t => R t+R (-t)) =ᶠ[𝓝[>] (0:ℝ)] (fun t => P t+P (-t)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply mul_left_cancel₀ (pow_ne_zero 2 (show t ≠ 0 from (show 0 < t from ht).ne'))
    linarith only [h t,h (-t),k t,k (-t)]
  have hi : Continuous (fun t => R t+R (-t)) := by fun_prop
  have hj : Continuous (fun t => P t+P (-t)) := by fun_prop
  have hd := tendsto_nhds_unique (Tendsto.congr' hh (hi.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)))
    (hj.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0))
  simp only [neg_zero] at hd
  linarith only [hd]

end Expansion
#print axioms Expansion.second

end LatticeFlow
end
end Landau.Sharp
