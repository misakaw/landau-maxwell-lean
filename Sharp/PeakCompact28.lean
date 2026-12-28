module
public import Sharp.PeakFrame28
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


variable {x : Point m d} {u : ℕ → Point m d}

@[fun_prop] theorem cov_cont (i j : Fin d) :
    Continuous (fun x : Point m d => cov x i j) := by unfold cov; fun_prop

@[fun_prop] theorem temp_cont (i : Fin d) :
    Continuous (fun x : Point m d => temp x i) := cov_cont _ _

theorem label_cont {k : Fin m} (h : 0 < x.1 k) :
    ContinuousAt (fun x : Point m d => label x k) x := by
  have hp := (Real.sqrt_pos.mpr h).ne'
  unfold label
  have hm : Continuous (fun p : Point m d => Real.sqrt (p.1 k)) := by fun_prop
  have hv : Continuous (fun p : Point m d => p.2 k) := by fun_prop
  exact (hm.continuousAt.inv₀ hp).smul hv.continuousAt

theorem mass_limit (h : Tendsto u atTop (𝓝 x)) (k : Fin m) :
    Tendsto (fun n => (u n).1 k) atTop (𝓝 (x.1 k)) :=
  ((show Continuous (fun p : Point m d => p.1 k) by fun_prop).tendsto x).comp h

theorem label_limit (h : Tendsto u atTop (𝓝 x)) {k : Fin m} (hp : 0 < x.1 k) :
    Tendsto (fun n => label (u n) k) atTop (𝓝 (label x k)) :=
  (label_cont hp).tendsto.comp h

theorem valid_limit (h : Tendsto u atTop (𝓝 x)) (hu : ∀ n, Valid (u n)) : Valid x := by
  have eq {F : Point m d → ℝ} (hf : Continuous F) {c : ℝ} (he : ∀ n, F (u n) = c) :
      F x = c := by
    refine tendsto_nhds_unique (hf.continuousAt.tendsto.comp h) ?_
    exact tendsto_const_nhds.congr fun n => (he n).symm
  constructor
  · exact fun k => ge_of_tendsto (mass_limit h k) (Eventually.of_forall fun n => (hu n).nonneg k)
  · exact eq (F := fun p => ∑ k, p.1 k) (by fun_prop) (fun n => (hu n).total)
  · intro i
    exact eq (F := fun p => ∑ k, Real.sqrt (p.1 k) * p.2 k i)
      (by fun_prop) (fun n => (hu n).centered i)
  · intro i j hij
    exact eq (cov_cont i j) (fun n => (hu n).diagonal i j hij)
  exact eq (F := fun p => ∑ i, temp p i) (by fun_prop) (fun n => (hu n).trace)

theorem valid_subsequence (hu : ∀ n, Valid (u n)) :
    ∃ x : Point m d, Valid x ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  let lo : Point m d := (0,fun _ _ => - Real.sqrt d)
  let hi : Point m d := (1,fun _ _ => Real.sqrt d)
  have hall : ∀ n, u n ∈ Icc lo hi := by
    intro n
    exact ⟨⟨(hu n).nonneg,fun k i => (abs_le.mp ((hu n).speed_le k i)).1⟩,
      ⟨(hu n).mass_le,fun k i => (abs_le.mp ((hu n).speed_le k i)).2⟩⟩
  obtain ⟨x,_,φ,hφ,he⟩ := isCompact_Icc.tendsto_subseq hall
  exact ⟨x,valid_limit he (fun n => hu _),φ,hφ,he⟩

end Peak

end
end Landau.Sharp
