module
public import Sharp.LatticeFlow29Expansion
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LatticeFlow

variable {Ω ι σ : Type} {f g h : Ω → ℝ} {t : ℝ}

structure Motion (Ω σ : Type) where
  path : ℝ → Ω → σ → ℝ → Ω
  weight : σ → ℝ

variable {Y : Motion Ω σ} {x : Ω} {a b u v : σ → ℝ}

def Coeff (Y : Motion Ω σ) (t : ℝ) (x : Ω) (f : Ω → ℝ) (a b : σ → ℝ) : Prop :=
  ∀ z, Expansion (fun s => f (Y.path t x z s)) (f x) (a z) (b z)

namespace Coeff

theorem const (Y : Motion Ω σ) (t : ℝ) (x : Ω) (c : ℝ) :
    Coeff Y t x (fun _ => c) 0 0 := fun _ => Expansion.const c

theorem add (hf : Coeff Y t x f a b) (hg : Coeff Y t x g u v) :
    Coeff Y t x (fun y => f y+g y) (fun z => a z+u z) (fun z => b z+v z) :=
  fun z => (hf z).add (hg z)

theorem mul (hf : Coeff Y t x f a b) (hg : Coeff Y t x g u v) :
    Coeff Y t x (fun y => f y*g y) (fun z => a z*g x+f x*u z)
      (fun z => b z*g x+a z*u z+f x*v z) := fun z => (hf z).mul (hg z)

theorem scale (hf : Coeff Y t x f a b) (c : ℝ) :
    Coeff Y t x (fun y => c*f y) (fun z => c*a z) (fun z => c*b z) :=
  fun z => (hf z).scale c

theorem sum {F : ι → Ω → ℝ} {A B : ι → σ → ℝ} (s : Finset ι)
    (h : ∀ i, Coeff Y t x (F i) (A i) (B i)) :
    Coeff Y t x (fun y => ∑ i ∈ s, F i y) (fun z => ∑ i ∈ s, A i z)
      (fun z => ∑ i ∈ s, B i z) :=
  fun z => Expansion.sum s fun i => h i z

end Coeff

/-- Only the coefficients of a fixed test at fixed nodes need to
depend continuously on the time variable. -/
def Regular (Y : Motion Ω σ) (f : Ω → ℝ) : Prop :=
  ∀ x, ∃ a b : ℝ → σ → ℝ, (∀ z, ContinuousOn (fun t => a t z) (Icc 0 1)) ∧
    (∀ z, ContinuousOn (fun t => b t z) (Icc 0 1)) ∧
    ∀ t ∈ Icc (0:ℝ) 1, Coeff Y t x f (a t) (b t)

theorem Regular.const (Y : Motion Ω σ) (c : ℝ) : Regular Y (fun _ => c) :=
  fun x => ⟨fun _ => 0, fun _ => 0, fun _ => continuousOn_const,fun _ => continuousOn_const,
    fun t _ => Coeff.const Y t x c⟩

theorem Regular.add (hf : Regular Y f) (hg : Regular Y g) :
    Regular Y (fun y => f y+g y) := by
  intro x
  obtain ⟨a,b,ha,hb,h⟩ := hf x
  obtain ⟨u,v,hu,hv,k⟩ := hg x
  exact ⟨fun t z => a t z+u t z,fun t z => b t z+v t z,
    fun z => (ha z).add (hu z),fun z => (hb z).add (hv z),
    fun t ht => (h t ht).add (k t ht)⟩

theorem Regular.mul (hf : Regular Y f) (hg : Regular Y g) :
    Regular Y (fun y => f y*g y) := by
  intro x
  obtain ⟨a,b,ha,hb,h⟩ := hf x
  obtain ⟨u,v,hu,hv,k⟩ := hg x
  exact ⟨fun t z => a t z*g x+f x*u t z,
    fun t z => b t z*g x+a t z*u t z+f x*v t z,
    fun z => ((ha z).mul continuousOn_const).add (continuousOn_const.mul (hu z)),
    fun z => (((hb z).mul continuousOn_const).add ((ha z).mul (hu z))).add
      (continuousOn_const.mul (hv z)),fun t ht => (h t ht).mul (k t ht)⟩

def smooth (Y : Motion Ω σ) : Submodule ℝ (Ω → ℝ) where
  carrier := {f | Regular Y f}
  zero_mem' := Regular.const Y 0
  add_mem' := fun h k => Regular.add h k
  smul_mem' := fun a _ h => (Regular.const Y a).mul h

variable [Fintype σ]

def Generates (Y : Motion Ω σ) (t : ℝ) (f g : Ω → ℝ) : Prop :=
  ∀ x, ∃ a b, Coeff Y t x f a b ∧ ∑ z, Y.weight z*b z = g x

theorem Regular.generator (hf : Regular Y f) :
    ∃ D : ℝ → Ω → ℝ, (∀ x, ContinuousOn (fun t => D t x) (Icc 0 1)) ∧
      ∀ t ∈ Icc (0:ℝ) 1, Generates Y t f (D t) := by
  choose a b _ hb h using hf
  refine ⟨fun t x => ∑ z, Y.weight z*b x t z,?_,fun t ht x => ⟨_,_,h x t ht,rfl⟩⟩
  exact fun x => continuousOn_finsetSum _ fun z _ => continuousOn_const.mul (hb x z)

theorem Generates.unique (hf : Generates Y t f g) (hk : Generates Y t f h) : g = h := by
  funext x
  obtain ⟨a,b,hb,he⟩ := hf x
  obtain ⟨u,v,hv,hw⟩ := hk x
  rw [← he,← hw]
  exact Finset.sum_congr rfl fun z _ => congrArg _ ((hb z).second (hv z))

#print axioms Regular.generator
#print axioms Generates.unique

end LatticeFlow
end
end Landau.Sharp
