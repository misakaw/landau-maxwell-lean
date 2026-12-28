module
public import Sharp.TriMoment28Motion
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation

open Arc (Speed)

variable {x z : ℝ} {B : ℝ → Coeff} {D : Coeff}
  {a b c d e : ℝ → ℝ} {a' b' c' d' e' : ℝ}

theorem Changes.column (hB : Changes x z B D) (j : Bool) (i : ℕ)
    (ha : Speed x z a a') (hb : Speed x z b b') (hc : Speed x z c c') :
    Speed x z (fun r => (B r).column j (a r) (b r) (c r) i)
      ((B x).column j a' b' c' i + D.column j (a x) (b x) (c x) i) := by
  cases j <;> rcases i with _|_|i <;> norm_num [Coeff.column]
  · apply ((hB.d₂.mul ha).sub (hB.turn₁.mul hc)).change; ring
  · apply (hB.d₁.mul hb).change; ring
  · apply ((hB.d₂.mul hc).add (hB.turn₁.mul ha)).change; ring
  · apply ((hB.d₂.mul ha).sub (hB.turn₁.mul hb)).change; ring
  · apply ((hB.d₂.mul hb).add (hB.turn₁.mul ha)).change; ring
  · apply (hB.d₁.mul hc).change; ring

theorem Changes.matrix (hB : Changes x z B D) (j : Bool) (i : ℕ)
    (ha : Speed x z a a') (hb : Speed x z b b') (hc : Speed x z c c')
    (hd : Speed x z d d') (he : Speed x z e e') :
    Speed x z (fun r => (B r).matrix j 1 (a r) (b r) (c r) (d r) (e r) i)
      ((B x).matrix j 0 a' b' c' d' e' i +
        D.matrix j 1 (a x) (b x) (c x) (d x) (e x) i) := by
  cases j <;> rcases i with _|_|_|_|i <;> norm_num [Coeff.matrix]
  · apply ((((hB.d₄.mul ha).add (hB.jump.mul (ha.neg.sub hd))).sub
      ((hB.turn₃.scale 2).mul hc)).sub hB.source).change;ring
  · apply ((hB.d₃.mul hb).sub (hB.turn₂.mul he)).change;ring
  · apply (((hB.d₄.sub hB.jump).mul hc).add (hB.turn₃.mul (ha.sub (ha.neg.sub hd)))).change;ring
  · apply ((hB.d₂.mul hd).add (hB.source.div_const 2)).change;ring
  · apply ((hB.d₃.mul he).add (hB.turn₂.mul hb)).change;ring
  · apply ((((hB.d₄.mul ha).add (hB.jump.mul hd)).sub
      ((hB.turn₃.scale 2).mul hb)).sub hB.source).change;ring
  · apply (((hB.d₄.sub hB.jump).mul hb).add (hB.turn₃.mul (ha.sub hd))).change;ring
  · apply ((hB.d₃.mul hc).sub (hB.turn₂.mul he)).change;ring
  · apply ((((hB.d₄.mul hd).add (hB.jump.mul ha)).add
      ((hB.turn₃.scale 2).mul hb)).add (hB.source.div_const 2)).change;ring
  · apply ((hB.d₃.mul he).add (hB.turn₂.mul hc)).change;ring

end Rotation

#print axioms Rotation.Changes.matrix

end
end Landau.Sharp.TriMoment
