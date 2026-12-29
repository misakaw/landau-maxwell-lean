module
public import Sharp.SplitHeat29Flight
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular
variable {n m l : ℕ} {f g : Space d → ℝ} {i j k : Fin d}

namespace SplitHeat
open Turn

open Landau.Velocity.Walk

namespace Profile

variable {G : Profile} {A : Scheme d} {T : ℝ}
    {ι : Type*} [Fintype ι] {B : Cloud ι d} {C : ℝ → ℝ}

def matrix (G : Profile) (A : Scheme d) (k : Fin d) (t : ℝ) :=
  adjusted (A.M t) (A.u t) (G.shift k t)

theorem energy_eq (G : Profile) (A : Scheme d) (k : Fin d) (hd : 2 ≤ d) (hu : 0 < A.u t)
    (hf : ContDiff ℝ ∞ f) :
    G.energy A k t f = budget (G.matrix A k t) (A.p t) (A.u t) f := by
  funext x
  have hh : heat (G.matrix A k t) f x =
      heat (A.M t) f x + heat (G.shift k t) f x / A.u t := by
    simp only [matrix,heat,adjusted,add_mul,Finset.sum_add_distrib,Finset.sum_div,div_mul_eq_mul_div]
  rw [energy_shift,Scheme.energy,budget,budget,backward_split hd _ hf,backward_split hd _ hf,hh]
  field_simp
  ring

variable [NeZero d] {u : Scalar d}

def score (G : Profile) (E : Experiment d) (A : Scheme d) (μ : Measure (Space d))
    (z v : Space d) (k : Fin d) (t : ℝ) (u f : Scalar d) :=
  Dual.terminal (G.matrix A k t) (A.p t) (A.u t) u f - 2*G.κ * Ray.terminal E μ z v t f

/-- Apply the same polynomial density result with the final
diffusion matrix shifted separately in the two subspaces. -/
theorem limit [IsProbabilityMeasure (law u)] (G : Profile) (E : Experiment d)
    (A : Scheme d) (k : Fin d) (hd : 2 ≤ d) (hs : Standard μ) (hr : Rich μ) (ht : 0 < t)
    (hp : 0 < A.u t) (z v : Space d)
    (hu : TagFields u) (he : tagLaw μ z 1 t = law u)
    (hf : ContDiff ℝ ∞ f) (hm : ∀ c, MemLp (X c f) 2 (law u)) :
    ∃ (N : ℕ → ℕ) (F : ℕ → Scalar d), (∀ n, Poly (N n) (F n)) ∧
      Tendsto (fun n => G.value A μ z v k t (F n)) atTop (𝓝 (G.score E A μ z v k t u f)) := by
  let R : Delta.Gauge := ⟨fun _ => 0,fun _ => 0,G.κ⟩
  let D : Scheme d := { A with M := G.matrix A k }
  have hd' : R.matrix D t = G.matrix A k t := by
    ext i
    simp [Delta.Gauge.matrix,R,Delta.offset,D]
  obtain ⟨N,F,hF,hl⟩ := R.limit E D hd hs hr ht hp z v hu he hf hm
  refine ⟨N,F,hF,?_⟩
  rw [Delta.Gauge.score,hd'] at hl
  refine hl.congr fun l => ?_
  rw [Delta.Gauge.value,value,R.energy_eq D hd hp (hF l).smooth,
    G.energy_eq A k hd hp (hF l).smooth,hd']

#print axioms limit
end Profile

end SplitHeat
end Dual
end
end Landau.Sharp
