module

public import Landau.PaperEntropy
public import Landau.KernelScale
public import Landau.InfiniteStart
public import Landau.AppendixTable
public import Landau.StochasticResults

/-!
# Landau–Maxwell

The raw statement is in `Landau.PaperStatement`, the proof of (3)–(3a)
in `Landau.Paper`, and the results in measure and stochastic form in
`Landau.Results` and `Landau.StochasticResults`. The elementary density
theorem does not depend on the stochastic realization or the determinant
checks of Appendix A. Run `lake env lean Audit.lean` after building.
-/
