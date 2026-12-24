module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Real quadratic forms used in the planar argument. Symmetry is built into
the representation. Each off-diagonal entry occurs only once. -/

noncomputable section
namespace Landau.Plane

set_option autoImplicit false
set_option maxHeartbeats 2500000

/-- Upper triangle of a real symmetric 2 by 2 matrix. -/
structure Sym2 where
  g11 : ℝ
  g12 : ℝ
  g22 : ℝ

namespace Sym2

def quad (G : Sym2) (x1 x2 : ℝ) : ℝ :=
    G.g11 * x1 * x1 +
    2 * G.g12 * x1 * x2 +
    G.g22 * x2 * x2

def PSD (G : Sym2) : Prop := ∀ x1 x2 : ℝ, 0 ≤ G.quad x1 x2

def tracePair (P G : Sym2) : ℝ :=
    P.g11 * G.g11 +
    2 * P.g12 * G.g12 +
    P.g22 * G.g22

end Sym2

/-- Upper triangle of a real symmetric 3 by 3 matrix. -/
structure Sym3 where
  g11 : ℝ
  g12 : ℝ
  g13 : ℝ
  g22 : ℝ
  g23 : ℝ
  g33 : ℝ

namespace Sym3

def quad (G : Sym3) (x1 x2 x3 : ℝ) : ℝ :=
    G.g11 * x1 * x1 +
    2 * G.g12 * x1 * x2 +
    2 * G.g13 * x1 * x3 +
    G.g22 * x2 * x2 +
    2 * G.g23 * x2 * x3 +
    G.g33 * x3 * x3

def PSD (G : Sym3) : Prop := ∀ x1 x2 x3 : ℝ, 0 ≤ G.quad x1 x2 x3

def tracePair (P G : Sym3) : ℝ :=
    P.g11 * G.g11 +
    2 * P.g12 * G.g12 +
    2 * P.g13 * G.g13 +
    P.g22 * G.g22 +
    2 * P.g23 * G.g23 +
    P.g33 * G.g33

end Sym3

/-- Upper triangle of a real symmetric 4 by 4 matrix. -/
structure Sym4 where
  g11 : ℝ
  g12 : ℝ
  g13 : ℝ
  g14 : ℝ
  g22 : ℝ
  g23 : ℝ
  g24 : ℝ
  g33 : ℝ
  g34 : ℝ
  g44 : ℝ

namespace Sym4

def quad (G : Sym4) (x1 x2 x3 x4 : ℝ) : ℝ :=
    G.g11 * x1 * x1 +
    2 * G.g12 * x1 * x2 +
    2 * G.g13 * x1 * x3 +
    2 * G.g14 * x1 * x4 +
    G.g22 * x2 * x2 +
    2 * G.g23 * x2 * x3 +
    2 * G.g24 * x2 * x4 +
    G.g33 * x3 * x3 +
    2 * G.g34 * x3 * x4 +
    G.g44 * x4 * x4

def PSD (G : Sym4) : Prop := ∀ x1 x2 x3 x4 : ℝ, 0 ≤ G.quad x1 x2 x3 x4

def tracePair (P G : Sym4) : ℝ :=
    P.g11 * G.g11 +
    2 * P.g12 * G.g12 +
    2 * P.g13 * G.g13 +
    2 * P.g14 * G.g14 +
    P.g22 * G.g22 +
    2 * P.g23 * G.g23 +
    2 * P.g24 * G.g24 +
    P.g33 * G.g33 +
    2 * P.g34 * G.g34 +
    P.g44 * G.g44

end Sym4

/-- Upper triangle of a real symmetric 7 by 7 matrix. -/
structure Sym7 where
  g11 : ℝ
  g12 : ℝ
  g13 : ℝ
  g14 : ℝ
  g15 : ℝ
  g16 : ℝ
  g17 : ℝ
  g22 : ℝ
  g23 : ℝ
  g24 : ℝ
  g25 : ℝ
  g26 : ℝ
  g27 : ℝ
  g33 : ℝ
  g34 : ℝ
  g35 : ℝ
  g36 : ℝ
  g37 : ℝ
  g44 : ℝ
  g45 : ℝ
  g46 : ℝ
  g47 : ℝ
  g55 : ℝ
  g56 : ℝ
  g57 : ℝ
  g66 : ℝ
  g67 : ℝ
  g77 : ℝ

namespace Sym7

def quad (G : Sym7) (x1 x2 x3 x4 x5 x6 x7 : ℝ) : ℝ :=
    G.g11 * x1 * x1 +
    2 * G.g12 * x1 * x2 +
    2 * G.g13 * x1 * x3 +
    2 * G.g14 * x1 * x4 +
    2 * G.g15 * x1 * x5 +
    2 * G.g16 * x1 * x6 +
    2 * G.g17 * x1 * x7 +
    G.g22 * x2 * x2 +
    2 * G.g23 * x2 * x3 +
    2 * G.g24 * x2 * x4 +
    2 * G.g25 * x2 * x5 +
    2 * G.g26 * x2 * x6 +
    2 * G.g27 * x2 * x7 +
    G.g33 * x3 * x3 +
    2 * G.g34 * x3 * x4 +
    2 * G.g35 * x3 * x5 +
    2 * G.g36 * x3 * x6 +
    2 * G.g37 * x3 * x7 +
    G.g44 * x4 * x4 +
    2 * G.g45 * x4 * x5 +
    2 * G.g46 * x4 * x6 +
    2 * G.g47 * x4 * x7 +
    G.g55 * x5 * x5 +
    2 * G.g56 * x5 * x6 +
    2 * G.g57 * x5 * x7 +
    G.g66 * x6 * x6 +
    2 * G.g67 * x6 * x7 +
    G.g77 * x7 * x7

def PSD (G : Sym7) : Prop := ∀ x1 x2 x3 x4 x5 x6 x7 : ℝ, 0 ≤ G.quad x1 x2 x3 x4 x5 x6 x7

def tracePair (P G : Sym7) : ℝ :=
    P.g11 * G.g11 +
    2 * P.g12 * G.g12 +
    2 * P.g13 * G.g13 +
    2 * P.g14 * G.g14 +
    2 * P.g15 * G.g15 +
    2 * P.g16 * G.g16 +
    2 * P.g17 * G.g17 +
    P.g22 * G.g22 +
    2 * P.g23 * G.g23 +
    2 * P.g24 * G.g24 +
    2 * P.g25 * G.g25 +
    2 * P.g26 * G.g26 +
    2 * P.g27 * G.g27 +
    P.g33 * G.g33 +
    2 * P.g34 * G.g34 +
    2 * P.g35 * G.g35 +
    2 * P.g36 * G.g36 +
    2 * P.g37 * G.g37 +
    P.g44 * G.g44 +
    2 * P.g45 * G.g45 +
    2 * P.g46 * G.g46 +
    2 * P.g47 * G.g47 +
    P.g55 * G.g55 +
    2 * P.g56 * G.g56 +
    2 * P.g57 * G.g57 +
    P.g66 * G.g66 +
    2 * P.g67 * G.g67 +
    P.g77 * G.g77

end Sym7

end Landau.Plane
