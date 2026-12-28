module
public import Sharp.PeakRotate28
public import Sharp.PeakTopology28
public import Sharp.PeakEnvelopeTime28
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


variable [NeZero d] {x : Point m d}

theorem valid_iff : Valid x ↔ Approachable x :=
  ⟨approachable_of_valid, Approachable.valid⟩

/-- The actual objective is jointly continuous on the whole algebraic
domain, including zero weights with nonzero energy coordinates. -/
theorem continuous_value (hd : 2 ≤ d) (m : ℕ) :
    ContinuousOn (fun p : Point m d × ℝ => value p.1 p.2)
      {p | Valid p.1 ∧ 0 < p.2} := by
  simpa only [valid_iff] using continuous_values hd m

theorem slice_unique (hd : 2 ≤ d) (hx : Valid x) (ht : 0 < t) :
    ∃! u, Slice x t u := by
  obtain ⟨u,hu,_⟩ := slice_exists hd hx ht
  exact ⟨u,hu,fun _ hv => hv.unique hd hx ht hu⟩

/-- The precise scaled Fisher objective in the prescribed temperature,
using the law of the visible atoms. -/
def objective (x : Point m d) (t : ℝ) (u : Space d → ℝ) : ℝ :=
  (Real.exp (2*t)-1) * (fisher u (prescribed (reference x) t) (order d) - d)

/-- The bound holds with no limit condition or strict-positivity condition
on the parameters. The upper bound on m is only needed for attainment. -/
theorem objective_upper (hd : 2 ≤ d) (hx : Valid x) (ht : 0 < t)
    {u : Space d → ℝ} (hu : Slice x t u) :
    objective x t u ≤ scaledSupremum d t :=
  (value_eq hd hx ht hu).symm.trans_le (section_upper hd (approachable_of_valid hx) ht)

def scores (d : ℕ) [NeZero d] (t : ℝ) (N : ℕ) : Set ℝ :=
  {v | ∃ m : ℕ, m ≤ N ∧ ∃ (x : Point m d) (u : Space d → ℝ),
    Valid x ∧ Slice x t u ∧ objective x t u = v}

theorem maximum (hd : 2 ≤ d) (ht : 0 < t) :
    IsGreatest (scores d t (d*d+d+2)) (scaledSupremum d t) := by
  constructor
  · obtain ⟨m,hm,x,hx,h⟩ := section_max hd ht
    obtain ⟨u,hu,_⟩ := slice_exists hd hx.valid ht
    exact ⟨m,hm,x,u,hx.valid,hu,(value_eq hd hx.valid ht hu).symm.trans h⟩
  · rintro v ⟨m,_,x,u,hx,hu,rfl⟩
    exact objective_upper hd hx ht hu

/-- If the sharp constant exceeds the initial limit, a positive-time
maximizer of the Fisher expression gives the entire excess. -/
theorem attain_fisher (hd : 2 ≤ d) (h : (d:ℝ)+1 < Twin.bestConstant d) :
    ∃ m : ℕ, m ≤ d*d+d+2 ∧ ∃ (x : Point m d) (t : ℝ) (u : Space d → ℝ),
      Valid x ∧ 0 < t ∧ scale t ≤ 13/16 ∧ Slice x t u ∧
        objective x t u = scaledSupremum d t ∧ scaledSupremum d t = Twin.bestConstant d := by
  obtain ⟨m,hm,x,t,hx,ht,hb,he⟩ := attain hd h
  obtain ⟨u,hu,_⟩ := slice_exists hd hx.valid ht
  have hv := (profile_pos (d := d) ht).symm.trans_le (profile_le hd t)
  have hsup := le_antisymm hv (he.symm.trans_le (section_upper hd hx ht))
  exact ⟨m,hm,x,t,u,hx.valid,ht,hb,hu,(value_eq hd hx.valid ht hu).symm.trans
    (he.trans hsup.symm),hsup⟩

/-- The all-time sharp conjecture in a form using only algebraic
parameters and the unique smooth log density at one positive time. -/
theorem valid_fisher_iff (hd : 2 ≤ d) :
    Twin.bestConstant d = (d:ℝ)+1 ↔
      ∀ (m : ℕ), m ≤ d*d+d+2 → ∀ (x : Point m d), Valid x →
        ∀ t : ℝ, 0 < t → scale t ≤ 13/16 →
          ∀ u, Slice x t u → objective x t u ≤ (d:ℝ)+1 := by
  rw [peak_iff hd]
  constructor
  · intro h m hm x hx t ht hb u hu
    exact (value_eq hd hx ht hu).symm.trans_le
      (h m hm x (approachable_of_valid hx) t ht hb)
  · intro h m hm x hx t ht hb
    obtain ⟨u,hu,_⟩ := slice_exists hd hx.valid ht
    exact (value_eq hd hx.valid ht hu).trans_le (h m hm x hx.valid t ht hb u hu)

#print axioms continuous_value
#print axioms maximum
#print axioms attain_fisher
#print axioms valid_fisher_iff

end Peak

end
end Landau.Sharp
