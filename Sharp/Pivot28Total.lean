module
public import Sharp.Pivot28Flow
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Prompt.Pivot
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

variable {A B : ℝ}

def total (k : Fin 3) (δ A B T t : ℝ) :=
  (∑ m, evolve (axis k A B) T t m*basis k δ t m) + fee δ A B T t

def totalRate (k : Fin 3) (δ A B T t : ℝ) :=
  (∑ m, evolve (axis k A B) T t m*
    (basisRate k δ t m-loss (basis k δ t) m)) + feeRate δ A B T t

theorem total_deriv (k : Fin 3) (δ A B T t : ℝ) :
    HasDerivAt (total k δ A B T) (totalRate k δ A B T t) t :=
  (evolve_pair Early.h3 (axis k A B) T t (F:=basis k δ) (G:=basisRate k δ t)
    (basis_diff k δ t)).add (fee_diff δ A B T t)

theorem total_end (k : Fin 3) (δ A B T : ℝ) :
    total k δ A B T T = A*PH (Axial.timeX T) δ + B*PC (Axial.timeX T) δ := by
  rw [total,evolve_top,basis,axis_pay,fee_end,PH,PC]
  ring

theorem base_due (hn : Standard μ₀) (ha : 0 < A) (hb : 0 < B)
    (hk : ∀ i, Velocity.diagonal μ₀ i ≤ Velocity.diagonal μ₀ k)
    (hz : Zone (Axial.timeX T) (diffusivity μ₀ k))
    (hx : Axial.timeX T ≤ 1/39) (hd : diffusivity μ₀ k ≤ 1/200)
    (ht : t ∈ Ioc 0 T) (hc : TaxBound μ₀ k t) :
    (baseGauge (diffusivity μ₀ k)).due (Clock.basic.scheme μ₀ k (axis k A B) T)
        μ₀ k (axis k A B) T t ≤
      totalRate k (diffusivity μ₀ k) A B T t := by
  have hz' : Zone (Axial.timeX t) (diffusivity μ₀ k) :=
    ⟨Axial.timeX_pos ht.1,(Axial.timeX_mono ht.2).trans hz.hi,hz.low,hz.top⟩
  obtain ⟨i,j,hi,hj,he⟩ := Early.pair k
  obtain ⟨hu,hv⟩ := hc i j hi hj he
  rw [Delta.due_eq Early.h3 hn _ _ _ _ _ ((Clock.valid_basic T).positive _ ht)]
  exact add_le_add (rate_bound hz' ((Axial.timeX_mono ht.2).trans hx) hd hi hj he hu hv
    (evolve_pos Early.h3 (Early.axis_pos k ha hb) ht.2) (evolve_eq hi hj A B T t))
    (extra_rate hn ha hb hk ht.1 T)

#print axioms total_deriv
#print axioms base_due

def bill (k : Fin 3) (δ κ A B T t : ℝ) :=
  total k δ A B T t +
    ∑ i, evolve (axis k A B) T t i *
      axis k (addH (Axial.timeX t) δ κ) (addC (Axial.timeX t) δ κ/2) i

end Prompt.Pivot

end Dual

end
end Landau.Sharp
