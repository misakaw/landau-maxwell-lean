module
public import Sharp.Facet29Datum
public import Mathlib.Tactic.FinCases
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Facet

open Crate (Quota)
open Digits.Vector (Expr)
open Quarry (Index Param)
open Market (Window box)
variable {j t v r s : ℝ}

variable {c : Datum Pair} {m : Datum ℝ}

/-- Bound both the numerator and the clearing denominator in the
same arithmetic expression for the physical data and the table. -/
theorem Matching.terms (h : Matching j t v c m) (i : Index) :
    Pair.Tracks j t v (c.num i) (m.num i) ∧ Pair.Tracks j t v (c.den i) (m.den i) := by
  have hn : Pair.Tracks j t v c.n m.n := (h.one).add (h.j)
  have hb : Pair.Tracks j t v c.b m.b := (h.one).sub (h.j)
  have hu : Pair.Tracks j t v c.u m.u := (h.one).sub ((h.s).mul (h.Z))
  have hud : Pair.Tracks j t v c.ud m.ud := ((h.Z).neg).sub ((h.s).mul (h.Zd))
  have hB : Pair.Tracks j t v c.B m.B := (h.one).sub ((hb).mul (h.s))
  have hBd : Pair.Tracks j t v c.Bd m.Bd := (hb).neg
  have hR : Pair.Tracks j t v c.R m.R := (h.Z).sub (((hn).mul (h.s)).mul (h.C₀))
  have hRd : Pair.Tracks j t v c.Rd m.Rd := (h.Zd).sub ((hn).mul ((h.C₀).add ((h.s).mul (h.C₀d))))
  have hC : Pair.Tracks j t v c.C m.C := (h.C₀).add (((h.v).mul (h.Z)).mul (hR))
  have hCd : Pair.Tracks j t v c.Cd m.Cd := (h.C₀d).add ((h.v).mul (((h.Zd).mul (hR)).add ((h.Z).mul (hRd))))
  have hA : Pair.Tracks j t v c.A m.A := (h.Z).sub (((h.j).mul (h.s)).mul (hC))
  have hAd : Pair.Tracks j t v c.Ad m.Ad := (h.Zd).sub ((h.j).mul ((hC).add ((h.s).mul (hCd))))
  have hJ : Pair.Tracks j t v c.J m.J := (hA).mul (hB)
  have hJd : Pair.Tracks j t v c.Jd m.Jd := ((hAd).mul (hB)).add ((hA).mul (hBd))
  have hG : Pair.Tracks j t v c.G m.G := (hB).mul (hC)
  have hE : Pair.Tracks j t v c.E m.E := (((hu).mul (hB)).mul (hJ)).mul (hJ)
  have hF : Pair.Tracks j t v c.F m.F := (h.one).sub ((((hn).mul (h.v)).mul (h.s)).mul (h.Z))
  have hN : Pair.Tracks j t v c.N m.N := ((hF).mul (hu)).mul (hu)
  have hNd : Pair.Tracks j t v c.Nd m.Nd := (((((hn).mul (h.v)).mul (hud)).mul (hu)).mul (hu)).add ((((hF).mul (h.two)).mul (hu)).mul (hud))
  have hCJ : Pair.Tracks j t v c.CJ m.CJ := ((hCd).mul (hJ)).sub ((hC).mul (hJd))
  have hNJ : Pair.Tracks j t v c.NJ m.NJ := ((hNd).mul (hJ)).sub ((hN).mul (hJd))
  have hNBJ : Pair.Tracks j t v c.NBJ m.NBJ := ((hNd).mul ((hB).mul (hJ))).sub ((hN).mul (((hBd).mul (hJ)).add ((hB).mul (hJd))))
  constructor
  · fin_cases i
    · exact (hB).mul (hJ)
    · exact (((hB).mul (h.s)).mul (hN)).neg
    · exact ((hB).mul (hN)).neg
    · exact hN
    · exact (((hB).mul (hB)).mul (hCJ)).sub ((((((h.two).mul (h.a)).mul (hC)).mul (hu)).mul (hB)).mul (hJ))
    · exact (hNBJ).sub (((((h.two).mul (h.a)).mul (hN)).mul (hu)).mul (hJ))
    · exact ((hN).mul (hB)).mul (hJ)
    · exact (((hB).mul (hB)).mul (hNJ)).sub (((((h.a).mul (hN)).mul (hu)).mul (hB)).mul (hJ))
    · exact (((hN).mul (hB)).mul (hB)).mul (hJ)
    · exact (((hB).mul (hB)).mul (((hN).mul (hJ)).add ((h.s).mul (hNJ)))).neg
    · exact (((((h.s).mul (hN)).mul (hB)).mul (hB)).mul (hJ)).neg
    · exact hB
    · exact ((h.a).mul (hu)).neg
  simp only [Datum.den]
  split
  · exact hG
  split
  · exact hE
  exact hu

#print axioms Matching.terms

end Facet
end
end Landau.Sharp
