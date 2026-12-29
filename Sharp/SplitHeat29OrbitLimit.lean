module
public import Sharp.SplitHeat29OrbitPairing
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

namespace Orbit

open Landau.Velocity.Walk

variable [NeZero d] {u : Scalar d}

def coldAction (k : Fin d) (f : Scalar d) (x : Space d) :=
  (1/order d)*∑ i, ∑ j, missing k i j * rot i j (rot i j f) x

def value (G : Profile) (A : Scheme d) (μ : Measure (Space d)) (z v : Space d)
    (k : Fin d) (t : ℝ) (f : Scalar d) :=
  G.value A μ z v k t f + A.u t * Ray.expect μ z t (coldAction k f)

def score (G : Profile) (E : Experiment d) (A : Scheme d) (μ : Measure (Space d))
    (z v : Space d) (k : Fin d) (t : ℝ) (u f : Scalar d) :=
  G.score E A μ z v k t u f + A.u t * sideForm k u f

theorem limit [IsProbabilityMeasure (law u)] (G : Profile) (E : Experiment d)
    (A : Scheme d) (k : Fin d) (hd : 2 ≤ d) (hs : Standard μ) (hr : Rich μ) (ht : 0 < t)
    (hp : 0 < A.u t) (z v : Space d)
    (hu : TagFields u) (he : tagLaw μ z 1 t = law u)
    (hf : ContDiff ℝ ∞ f) (hm : ∀ c, MemLp (X c f) 2 (law u)) :
    ∃ (N : ℕ → ℕ) (F : ℕ → Scalar d), (∀ n, Poly (N n) (F n)) ∧
      Tendsto (fun n => value G A μ z v k t (F n)) atTop (𝓝 (score G E A μ z v k t u f)) := by
  have h : Tails (law u) := he ▸ hr.tail z t ht
  have hD : Detect (law u) := he ▸ hr.detect z t ht
  have hY : MeasurePreserving (Shift.clockRay E μ t z v 0) E.P (law u) :=
    he ▸ Ray.at_zero E hd hs ht z v
  have hV := Ray.velocity_lp E hd hs hr ht v
  obtain ⟨U,hU,hc⟩ := mem_closure_iff_seq_limit.mp (h.closure hD hf hm)
  have hv (j : ℕ) : ∃ (n : ℕ) (g : Scalar d), Poly n g ∧
      ∀ c, ⇑(U j c) =ᵐ[law u] X c g := hU j
  choose N F hF hg using hv
  refine ⟨N,F,hF,?_⟩
  have hl := ((continuous_eval (G.matrix A k t) (A.p t) (A.u t) hu).tendsto _).comp hc
  have hk := ((Ray.continuous_pulled hY hV).tendsto _).comp hc
  have hs' := ((side_cont k hu).tendsto _).comp hc
  rw [evaluate_strip] at hl
  rw [Ray.pulled_strip] at hk
  rw [side_strip] at hs'
  refine ((hl.sub (hk.const_mul (2*G.κ))).add (hs'.const_mul (A.u t))).congr fun j => ?_
  have eq : U j = strip (fun c => h.lp ((hF j).channel c)) := by
    apply PiLp.ext
    intro c
    exact Lp.ext ((hg j c).trans (h.lp ((hF j).channel c)).coeFn_toLp.symm)
  change evaluate _ _ _ hu (U j) - 2*G.κ*Ray.pulled hY hV (U j) +
    A.u t*sideEval k hu (U j) = _
  have hside : (∫ x, coldAction k (F j) x ∂law u) = sideForm k u (F j) :=
    (side_poly h hu k (hF j)).value
  rw [eq,evaluate_strip,Ray.pulled_strip,side_strip,value,Profile.value,Ray.expect,Ray.expect,
    he,G.energy_eq A k hd hp (hF j).smooth,h.terminal_poly hu _ _ _ (hF j),
    ← Ray.terminal_poly E hd hs hr ht z v (hF j),hside]
  rfl

#print axioms limit

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
