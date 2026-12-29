module
public import Sharp.Branch29Run
public import Sharp.Stage29Step
public import Sharp.March29Scheme
public import Sharp.Seed29Mixture
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Branch
variable {d : ℕ}

open scoped BigOperators
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout Grid)
open Stage Roll
variable {T r c h : ℝ} {x z : Space d} {k : Fin d} {i n : ℕ}
  {M : ℝ → Space d} {f : Space d → ℝ}

structure Mesh (d : ℕ) (T : ℝ) where
  grid : Grid T
  heat : ℕ → Space d

abbrev Node (d : ℕ) := State d × ℝ

def beginAt (x : Space d) : Node d := (⟨x,0⟩,0)

def advance (k : Fin d) (x : Space d) (h : ℝ) (z : Space d) (u : Draw d) (p : Node d) :
    Node d :=
  (p.1.step k h z u, p.2+stepSignal k x h u.2)

namespace Mesh

variable (m : Mesh d T) (k : Fin d) (x : Space d)

abbrev Words := Word m.grid.size (Draw d)
def update (i : ℕ) := advance k x (m.grid.dt i) (m.heat i)
def path (w : m.Words) := run (beginAt x) (m.update k x) w

def avg (i : ℕ) (g : Node d → ℝ) := 𝔼 w, g (m.path k x w i)

theorem avg_next (hi : i < m.grid.size) (g : Node d → ℝ) :
    m.avg k x (i+1) g = m.avg k x i (fun p => 𝔼 u, g (m.update k x i u p)) := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  exact step_average _ _ hi g

theorem avg_zero (g : Node d → ℝ) : m.avg k x 0 g = g (beginAt x) := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  exact Fintype.expect_const (ι:=m.Words) (g (beginAt x))

def U (i : ℕ) : Readout d where
  eval f := m.avg k x i (fun p => p.1.out.eval f)
  add := by
    intro n f g hf hg
    simp only [avg,fun w => (m.path k x w i).1.out.add hf hg,Finset.expect_add_distrib]
  mul := by
    intro n f hf a
    simp only [avg,fun w => (m.path k x w i).1.out.mul hf a,← Finset.mul_expect]

def V (i : ℕ) : Readout d where
  eval f := m.avg k x i (fun p => p.2*p.1.out.eval f)
  add := by
    intro n f g hf hg
    simp only [avg,fun w => (m.path k x w i).1.out.add hf hg,mul_add,
      Finset.expect_add_distrib]
  mul := by
    intro n f hf a
    simp only [avg,fun w => (m.path k x w i).1.out.mul hf a,Finset.mul_expect]
    exact Finset.expect_congr rfl fun _ _ => by ring

theorem initial (hf : Poly n f) :
    (m.U k x 0).eval f = f x ∧ (m.V k x 0).eval f = 0 := by
  have h : (beginAt x).1.out.eval f =
      (Seed.atom x).eval f :=
    Seed.uniqueness ((show Ready (0 : Flex.Mat d) from Or.inl rfl).wick x)
      (Seed.atom_wick x) hf
  simp only [U,V,avg_zero,h]
  exact ⟨rfl,zero_mul _⟩

structure Suitable (r : ℝ) (M : ℝ → Space d) : Prop where
  supply : ∀ i, i < m.grid.size → Supply (m.heat i) (m.grid.dt i) r
  near : ∀ i, i < m.grid.size →
    Near (m.heat i) (M (m.grid.time i)) (radius r (m.grid.dt i)) (r+1)

theorem fits (hd : 2 ≤ d) (hr : Limits k x r) (hs : m.Suitable r M)
    (w : m.Words) (hi : i ≤ m.grid.size) : (m.path k x w i).1.Fits r := by
  induction i with
  | zero =>
    exact ⟨Or.inl rfl,hr.entry,by
      change Matrix.trace (0 : Flex.Mat d) ≤ r
      rw [Matrix.trace_zero]
      exact zero_le_one.trans hr.one⟩
  | succ i ih =>
    unfold path
    rw [succ _ _ _ (show i < m.grid.size from hi)]
    exact (ih (Nat.le_of_succ_le hi)).step hd k (hs.supply i hi) _

theorem positive (hd : 2 ≤ d) (hr : Limits k x r) (hs : m.Suitable r M) (w : m.Words)
    (hi : i < m.grid.size) : (m.path k x w (i+1)).1.Q.PosDef := by
  unfold path
  rw [succ _ _ _ hi]
  exact (m.fits k x hd hr hs w hi.le).positive hd k (hs.supply i hi) _

end Mesh

#print axioms Mesh.initial
#print axioms Mesh.positive

end Branch
end
end Landau.Sharp
