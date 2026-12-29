module
public import Sharp.March29Moments
public import Sharp.Chime29Limit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace March
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
variable {n : ℕ} {T t : ℝ} {ν : Curve d} {M : ℝ → Space d}
    {W : ℝ → Hot.Form d} {z : Space d} {k : Fin d}
    {f g : Space d → ℝ}

/-- The hypotheses are local errors, initial values, and a terminal
representation by finite observed mixtures. No limit law is an input. -/
structure Delivers (P : ℕ → Glide.Packet d) (μ : Measure (Space d))
    (M : ℝ → Space d) (k : Fin d) (z : Space d) (T : ℝ) : Prop where
  caps : ∃ c L, 0 ≤ c ∧ 0 ≤ L ∧ ∀ᶠ m in atTop, (P m).Bounded c L
  data : ∃ (r : ℕ → Grid T) (U V : ℕ → ℕ → Readout d),
    Fine r ∧ Start μ U V ∧ Scheme r M k z U V ∧
    ∀ᶠ m in atTop, ∀ ⦃n f⦄, Poly (d:=d) n f →
      (U m (r m).size).eval f = (∫ x, f x ∂(P m).prob) ∧
      (V m (r m).size).eval f = (P m).signed f

theorem Delivers.endpoint {P : ℕ → Glide.Packet d}
    (h : Delivers P (ν 0) M k z T)
    (hν : Law M ν) (hW : Hot.Equation W M ν k (fun _ => z) 0 T)
    (hM : ∀ i, ContinuousOn (fun u => M u i) (Icc 0 T)) (hT : 0 ≤ T) :
    Chime.Endpoint P (ν T) (W T) 2 := by
  obtain ⟨r,U,V,hr,hs,hx,he⟩ := h.data
  refine ⟨h.caps,?_,?_⟩
  · intro n p hp
    exact (hx.moments hr hs hν hW hM hT hp).1.congr'
      (he.mono fun m hm => (hm hp).1)
  intro n p hp
  exact (hx.moments hr hs hν hW hM hT hp).2.congr'
    (he.mono fun m hm => (hm hp).2)

open Landau.Velocity.Walk
variable [NeZero d] {ι : Type*} [Fintype ι] {J : Cloud ι d}
    {y F B c C I K v ε : ℝ}

def FromMeshes (J : Cloud ι d) (k : Fin d) (T F y B c C I K v ε : ℝ) : Prop :=
  ∃ A : ℕ → Chime.Trial ι d,
    (∀ᶠ m in atTop, (A m).Controlled J.p k F y B c C I K v ε) ∧
    ∀ i, Delivers (fun m => (A m).packet y i) (tagFlow J i 0)
      (prescribed J.start) k (Hot.arm k (J.z i)) T

theorem FromMeshes.sequence (hd : 2 ≤ d) (hs : Standard J.start) (ht : 0 < T)
    (h : FromMeshes J k T F y B c C I K v ε) :
    Nonempty (Chime.Sequence J k T F y B c C I K v ε) := by
  obtain ⟨A,hc,ha⟩ := h
  obtain ⟨W,hW⟩ := Hot.laws hd hs ht k
  refine ⟨⟨A,hc,W,hW,fun i => ?_⟩⟩
  exact (ha i).endpoint ((rich hd hs).law _) (hW i).eqn
    (fun j => (prescribed_cont _ j).continuousOn) ht.le

#print axioms Delivers.endpoint
#print axioms FromMeshes.sequence

end March
end
end Landau.Sharp
