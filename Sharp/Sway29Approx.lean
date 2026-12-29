module
public import Sharp.Sway29Route
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sway
open Flex AngleMix
variable {d : ℕ}
variable {n : ℕ} {w : Fin n → ℝ}

variable {ι : Type*} [Fintype ι] {p : ι → ℝ} {j : Fin d}
variable {B P c C f I J v y : ℝ}

/-- A finite comparison with explicit tolerance. All Gaussian weights,
matrices and motions, and both characteristic costs, belong to this
single comparison. The number of components can depend on ε. -/
def Approx (p : ι → ℝ) (j : Fin d) (f y P B c C I J v ε : ℝ) : Prop :=
  ∃ (n m : ℕ) (R : ι → Track n d) (S : ι → Track m d)
    (M : Space d) (L : ι → ℝ) (s : ℝ),
    s ∈ Icc 0 y ∧ 0 ≤ M j ∧ (∀ i, 0 ≤ L i) ∧
    f * average p R j s ≤ B+ε ∧
    average p S j 0 = f * average p R j y ∧
    P-ε ≤ average p S j 1 ∧
    (∀ x ∈ Icc s y, ∀ i, (R i).BoundedAt j M (c+ε) (L i) x) ∧
    (∀ x ∈ Icc 0 1, ∀ i, (S i).BoundedAt j 0 (C+ε) (L i) x) ∧
    (∀ x ∈ Icc s y, ∑ i, p i * (R i).rate x ≤ I+ε) ∧
    (∀ x ∈ Icc 0 1, ∑ i, p i * (S i).rate x ≤ J+ε) ∧
    ∑ i, p i * L i ≤ v+ε

theorem of_approx (hp : ∀ i, 0 ≤ p i) (hf : 0 < f)
    (hc : 0 < c) (hC : 0 < C) (hb : 0 ≤ B)
    (h : ∀ ε, 0 < ε → Approx p j f y P B c C I J v ε) :
    P ≤ f*y*Real.sqrt (I*(2*c*v)) + B + Real.sqrt (J*(2*C*v)) := by
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by exact tendsto_id)
  have ha (x : ℝ) : Tendsto (fun ε : ℝ => x+ε) (𝓝[>] 0) (𝓝 x) := by
    simpa only [add_zero] using ht.const_add x
  have hz : Tendsto (fun ε : ℝ => P-ε) (𝓝[>] 0) (𝓝 P) := by
    simpa only [sub_zero] using ht.const_sub P
  apply route_limit hz (ha B) (ha I) (ha J) (ha c) (ha C) (ha v)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  obtain ⟨n,m,R,S,M,L,s,hs,hm,hl,h₀,h₁,h₂,hr,hq,hi,hk,hv⟩ := h ε he
  exact h₂.trans (route hp hl hf (add_pos hc he) (add_pos hC he) hs hm
    (add_nonneg hb he.le) h₀ h₁ hr hq hi hk hv)

#print axioms of_approx

end Sway
end
end Landau.Sharp
