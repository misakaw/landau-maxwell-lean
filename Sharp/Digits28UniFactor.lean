module
public import Sharp.Digits28UniExtract
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Uni

open Term

def scale (q : Term) := 1-q^4
def low (q : Term) := scale q-(q^4-q^12)/2
def high (q : Term) := scale q+(q^4-q^12)/4
def clock (q : Term) := 4*q^4*(1-q)
def den (q : Term) := 8*scale q*clock q

def band : Segment := ⟨76,77,77⟩
def dummy : Segment := ⟨0,1,1⟩

theorem band_check {c : Config} {f : Term} (hc : verify c band dummy f = true)
    {q : ℝ} (hq : q ∈ Set.Icc (76/77:ℝ) 1) : 0 ≤ f.eval q 0 :=
  nonneg (by decide) (by decide) hc
    (by norm_num [band,Segment.lo,Segment.hi])
    (by norm_num [dummy,Segment.lo,Segment.hi])
    (by norm_num [band,Segment.lo,Segment.hi];exact hq)
    (by norm_num [dummy,Segment.lo,Segment.hi])

def subtest (P : Term) (a b d : ℕ) (p : Series) : Term :=
  (Term.val a*P)/b-(terms X p)/d

theorem target {ι : Type} {T : Table ι} {r : Row ι} {a b d c : ℕ} {p : Series} {w : ℕ}
    {P : Term} {cf : Config} (hT : 0 < T.den) (hw : 1 < w) (hc : 0 < c) (hd : 0 < d)
    (hr : agrees w T.powers r (c*T.den) p d = true)
    (hv : verify cf band dummy (subtest P a b d p) = true)
    {q : ℝ} (hq : q ∈ Set.Icc (76/77:ℝ) 1) :
    weighted q (T.sol q) r / c ≤ a*P.eval q 0 / b := by
  have hh := band_check hv hq
  rw [subtest,eval_sub,eval_frac,eval_mul,eval_frac,terms_eval,eval_X] at hh
  rw [extract T hT hw hc hd hr]
  exact sub_nonneg.mp hh

#print axioms target

end Uni

end
end Landau.Sharp.Digits
