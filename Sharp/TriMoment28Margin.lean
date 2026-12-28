module
public import Sharp.TriMoment28Den
public import Sharp.Digits28UniFactor
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

open Digits
namespace Estimates

def margin (P : Term) (a b d : ℕ) (p : Series) : Term :=
  subtest P a b d p - ((Term.val 1 - Term.X)*P)/200

theorem inside_target {T : Table ι} {r : Row ι} {a b d m : ℕ} {p : Series} {w : ℕ}
    {P : Term} {cf : Config} (hT : 0 < T.den) (hw : 1 < w) (hm : 0 < m) (hd : 0 < d)
    (hr : agrees w T.powers r (m*T.den) p d = true)
    (hv : verify cf band dummy (margin P a b d p) = true)
    {q : ℝ} (hq : q ∈ Icc (76/77:ℝ) 1) :
    weighted q (T.sol q) r / m + (1-q)*P.eval q 0 / 200 ≤ a*P.eval q 0 / b := by
  have hh := band_check hv hq
  rw [margin,Term.eval_sub,sub_nonneg] at hh
  simp only [subtest,Term.eval_sub,Term.eval_frac,Term.eval_mul,terms_eval,Term.eval_X] at hh
  rw [extract T hT hw hm hd hr]
  change (((1:ℕ):ℝ)-q)*P.eval q 0/((200:ℕ):ℝ) ≤ a*P.eval q 0/b - (Digits.Uni.value q p)/d at hh
  push_cast at hh
  linarith only [hh]

theorem Within.eventually {f : ℕ → ℝ} {z : ℝ} (hf : Within f (z-(1-q)/200))
    (hq : q < 1) : ∀ᶠ n in atTop, f n ≤ z := by
  obtain ⟨v,hv,hf⟩ := hf
  exact (hf.eventually (gt_mem_nhds (show v < z by linarith))).mono fun _ h => h.le

end Estimates

#print axioms Estimates.inside_target

end
end Landau.Sharp.TriMoment
