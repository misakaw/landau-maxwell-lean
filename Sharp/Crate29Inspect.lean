module
public import Sharp.Crate29Valid
public import Sharp.Crate29Catalog
public import Sharp.Splice29Course
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Crate

open Splice (ID active source)
open Catalog (grid)

def startNum (b : Bool) (i : ID) : ℕ :=
  if b then (if i = 85 then 1 else 0)
  else if i = 0 ∨ i = 101 then 1 else 0

def inspect (b : Bool) (i : ID) : Bool :=
  let n := startNum b i
  let z := grid b
  (decide (n = 0) || decide ((z i).dist = 0)) && verify z i (active b i) n

theorem startNum_val (b : Bool) (i : ID) : (startNum b i:ℝ) = source b i := by
  cases b
  · simp only [startNum,source,Bool.false_eq_true,↓reduceIte,Splice.project_full,
      Splice.hotSeed]
    split <;> simp
  by_cases hi : i = 85
  · subst i
    have hv : Splice.live true 85 = true := by decide
    simp [source,Splice.project,hv,Splice.coldSeed,startNum]
  by_cases he : i = 0
  · subst i
    have hv : Splice.live true 0 = false := by decide
    simp [source,Splice.project,hv,startNum]
  simp [source,Splice.project,Splice.coldSeed,startNum,hi,he]

theorem passed {b : Bool} {i : ID} (h : inspect b i) :
    (grid b i).test ∧ valid (grid b) (grid b i) (active b i) ∧
    ∀ x, |x| ≤ 1 → ∀ j S, (grid b i).trial x j S 0 = source b i := by
  simp only [inspect,verify,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  exact ⟨h.2.1.1,h.2.2,fun _ hx j S =>
    (zero_ok hx h.2.1.2 (fun hn => h.1.resolve_left hn) j S).trans (startNum_val b i)⟩

#print axioms passed

end Crate
end
end Landau.Sharp
