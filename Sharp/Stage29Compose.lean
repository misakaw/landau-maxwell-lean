module
public import Sharp.Stage29Error
public import Sharp.Seed29Control
public import Sharp.Roll29Flow
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Stage
variable {d : ℕ}

open Flex (Mat)
open scoped Matrix
variable {A B Q : Mat d} {Y u z : Space d} {i j k : Fin d} {s t : ℝ}
open Seed
open March (Readout)
open Landau.Sharp.Dual
variable {n : ℕ} {f : Space d → ℝ} {r c : ℝ}
variable {U V W X Z : Readout d} {a b h τ e : ℝ} {M p : Space d}

structure Pass (U V W X Z : Readout d) (A B : Mat d) (z : Space d) (a b h r : ℝ) : Prop where
  cold : Segment U V A 0 a r
  hot : Segment V W B 0 b r
  drift : Segment W X (-1) 0 h r
  heat : Segment X Z 0 z h r

/-- The heat discrepancy is represented by another bounded generator.
Here τ is a uniform upper bound on the one-step displacements. -/
def Near (z M : Space d) (τ r : ℝ) : Prop :=
  ∃ p, Small 0 p r ∧ ∀ i, z i = M i + τ*p i

theorem Near.price (hz : Near z M τ r) (ht : 0 ≤ τ) (hU : U ∈ Seed.bounded r)
    (hf : Control f r c) :
    |U.eval (gen 0 z f)-U.eval (gen 0 M f)| ≤ c*τ := by
  obtain ⟨p,hp,hz⟩ := hz
  obtain ⟨n,hf'⟩ := hf.poly
  rw [Roll.heat_perturb U z M p τ hz hf',abs_mul,abs_of_nonneg ht,mul_comm c τ]
  exact mul_le_mul_of_nonneg_left (hf.once _ (hp.mem hU)) ht

theorem chain {u v w c c' : ℝ} (h : |u-v| ≤ c) (k : |v-w| ≤ c') :
    |u-w| ≤ c+c' := (abs_sub_le u v w).trans (add_le_add h k)

namespace Pass
variable (hp : Pass U V W X Z A B z a b h r)
include hp

theorem drift_cost (ht : Range a b h τ) (hf : Control f r c) :
    |W.eval (gen (-1) 0 f)-U.eval (gen (-1) 0 f)| ≤ c*τ+c*τ :=
  chain ((hf.first hp.hot hp.drift.small).trans (mul_le_mul_of_nonneg_left ht.hot.2 hf.nn))
    ((hf.first hp.cold hp.drift.small).trans (mul_le_mul_of_nonneg_left ht.cold.2 hf.nn))

theorem heat_cost (ht : Range a b h τ) (hz : Near z M τ r) (hf : Control f r c) :
    |X.eval (gen 0 z f)-U.eval (gen 0 M f)| ≤ c*τ+c*τ+c*τ+c*τ :=
  chain (chain (chain
    ((hf.first hp.drift hp.heat.small).trans (mul_le_mul_of_nonneg_left ht.short hf.nn))
    ((hf.first hp.hot hp.heat.small).trans (mul_le_mul_of_nonneg_left ht.hot.2 hf.nn)))
    ((hf.first hp.cold hp.heat.small).trans (mul_le_mul_of_nonneg_left ht.cold.2 hf.nn)))
    (hz.price (ht.time.trans ht.short) hp.cold.left hf)

/-- The hot linear term is evaluated after the cold turn.
It disappears when averaging in the independent hot variable. -/
theorem ordinary (ht : Range a b h τ) (hz : Near z M τ r) (hf : Control f r c) :
    |Z.eval f - (U.eval f + a*U.eval (gen A 0 f) +
      a^2/2*U.eval (gen A 0 (gen A 0 f)) +
      b*V.eval (gen B 0 f) + b^2/2*U.eval (gen B 0 (gen B 0 f)) +
      h*(U.eval (gen (-1) 0 f) + U.eval (gen 0 M f)))| ≤ 11*c*τ^3 :=
  combo hf.nn ht (hf.base hp.cold).2.2 (hf.base hp.hot).2.2
    (hf.base hp.drift).2.1 (hf.base hp.heat).2.1
    (hf.second hp.cold hp.hot.small) (hp.drift_cost ht hf) (hp.heat_cost ht hz hf)

theorem signed (ht : Range a b h τ) (he : |e| ≤ τ) (hf : Control f r c) :
    |e*Z.eval f - (e*V.eval f + e*b*U.eval (gen B 0 f))| ≤ 4*c*τ^3 :=
  combo_signed hf.nn ht he (hf.base hp.hot).2.1
    (hf.base hp.drift).1 (hf.base hp.heat).1 (hf.first hp.cold hp.hot.small)

end Pass

#print axioms Pass.ordinary
#print axioms Pass.signed

end Stage
end
end Landau.Sharp
