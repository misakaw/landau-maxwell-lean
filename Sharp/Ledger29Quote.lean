module
public import Sharp.Aperture29Frame
public import Sharp.Quarry29Total
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Ledger

/-- The thirteen scalar coefficients used to evaluate the matrix cost on
the reconstructed frame. -/
def quoteAt (f : Sill.Frame) : Quarry.Param :=
  Fin.cons (1 / f.m) <|
  Fin.cons (-(f.S * f.N / f.m)) <|
  Fin.cons (-(f.N / f.m)) <|
  Fin.cons (f.N * f.B / f.m) <|
  Fin.cons (f.h - 2 * (2/5:ℝ) * f.m) <|
  Fin.cons (f.u*f.N + f.B*f.n - 2*(2/5:ℝ)*f.B*f.N) <|
  Fin.cons (f.B*f.N*f.s) <|
  Fin.cons (f.n - (2/5:ℝ)*f.N) <|
  Fin.cons (f.N*f.s) <|
  Fin.cons (-(f.s*f.N + f.S*f.n)) <|
  Fin.cons (-(f.S*f.N*f.s)) <|
  Fin.cons f.s <|
  Fin.cons (-(2/5:ℝ)) (fun i => Fin.elim0 i)

theorem quoteAt_last (f : Sill.Frame) : quoteAt f 12 = -(2/5:ℝ) := by
  have hi : (12 : Fin 13) = Fin.last 12 := by ext; rfl
  have h : quoteAt f (Fin.last 12) = -(2/5:ℝ) := by
    unfold quoteAt
    simp only [Fin.cons_last]
    rfl
  calc
    quoteAt f 12 = quoteAt f (Fin.last 12) := congrArg (quoteAt f) hi
    _ = -(2/5:ℝ) := h

end Ledger
end
end Landau.Sharp
