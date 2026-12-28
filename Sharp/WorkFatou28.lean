module
public import Sharp.TimeFatou
public import Sharp.SpeedLimit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Work

variable {M : ℝ → Fin d → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}


theorem integral_upper {F : ℕ → Ω → ℝ} {g : Ω → ℝ} {a : ℕ → ℝ} {B : ℝ}
    (hf : ∀ᵐ w ∂P, Tendsto (fun n => F n w) atTop (𝓝 (g w)))
    (hi : ∀ n, Integrable (F n) P) (hn : ∀ n w, 0 ≤ F n w)
    (h : ∀ n, (∫ w, F n w ∂P) ≤ a n) (ha : Tendsto a atTop (𝓝 B)) :
    (∫ w, g w ∂P) ≤ B := by
  obtain ⟨C,hC⟩ := ha.bddAbove_range
  have hb (n : ℕ) : (∫ w, F n w ∂P) ∈ Icc (0:ℝ) C :=
    ⟨integral_nonneg (hn n),(h n).trans (hC (Set.mem_range_self n))⟩
  obtain ⟨x,_,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq hb
  have hl' := ha.comp hφ.tendsto_atTop
  have hx : x ≤ B := le_of_tendsto_of_tendsto hl hl' (Eventually.of_forall fun n => h (φ n))
  refine le_trans ?_ hx
  refine (real_fatou_bound (g := fun n => F (φ n)) ?_ (fun n => hi (φ n))
    (fun n => hn (φ n)) hl).2
  exact hf.mono fun w hw => hw.comp hφ.tendsto_atTop

theorem sq_expand {p v : Ω → ℝ} (hp : MemLp p 2 P) (hv : MemLp v 2 P) (ε : ℝ) :
    (∫ w, (v w - ε*p w)^2 ∂P) = (∫ w, v w^2 ∂P) -
      2*ε*(∫ w, p w*v w ∂P) + ε^2*(∫ w, p w^2 ∂P) := by
  have hi : Integrable (fun z => 2*ε*(p z*v z)) P :=
    (hp.integrable_mul hv).const_mul (2*ε)
  rw [← integral_const_mul,← integral_const_mul,← integral_sub hv.integrable_sq hi,
    ← integral_add (hv.integrable_sq.sub' hi) (hp.integrable_sq.const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

/-- A weak-strong pairing without a dominating function. The nonnegative
square is tested at every positive amplitude before taking it to zero. -/
theorem pair_lower {p v : Ω → ℝ} {q w : ℕ → Ω → ℝ} {C K : ℝ}
    (hp : MemLp p 2 P) (hv : MemLp v 2 P)
    (hq : ∀ n, MemLp (q n) 2 P) (hw : ∀ n, MemLp (w n) 2 P)
    (hQ : ∀ᵐ z ∂P, Tendsto (fun n => q n z) atTop (𝓝 (p z)))
    (hW : ∀ᵐ z ∂P, Tendsto (fun n => w n z) atTop (𝓝 (v z)))
    (hC : ∀ n, (∫ z, q n z^2 ∂P) ≤ C)
    (hs : Tendsto (fun n => ∫ z, w n z^2 ∂P) atTop (𝓝 (∫ z, v z^2 ∂P)))
    (hK : ∀ n, K ≤ ∫ z, q n z * w n z ∂P) :
    K ≤ ∫ z, p z * v z ∂P := by
  have hle (ε : ℝ) (he : 0 < ε) :
      K ≤ (∫ z, p z * v z ∂P) + ε*C/2 := by
    have h := integral_upper (F := fun n z => (w n z - ε*q n z)^2)
      (g := fun z => (v z - ε*p z)^2)
      (P := P) (B := (∫ z, v z^2 ∂P) - 2*ε*K + ε^2*C) (a := fun n => (∫ z, w n z^2 ∂P) - 2*ε*K + ε^2*C)
    have hr : (∫ z, (v z - ε*p z)^2 ∂P) ≤
        (∫ z, v z^2 ∂P) - 2*ε*K + ε^2*C := by
      refine h ?_ (fun n => ((hw n).sub ((hq n).const_mul ε)).integrable_sq)
        (fun _ _ => sq_nonneg _) ?_ ((hs.sub_const _).add_const _)
      · filter_upwards [hQ,hW] with z hz hz'
        exact (hz'.sub (hz.const_mul ε)).pow _
      · intro n
        rw [sq_expand (hq n) (hw n)]
        exact add_le_add (sub_le_sub_left (mul_le_mul_of_nonneg_left (hK n)
          (by positivity : 0 ≤ 2*ε)) _) (mul_le_mul_of_nonneg_left (hC n) (sq_nonneg _))
    rw [sq_expand hp hv] at hr
    have hp2 : 0 ≤ (∫ z, p z^2 ∂P) := integral_nonneg fun _ => sq_nonneg _
    apply le_of_mul_le_mul_left _ he
    linarith only [hr,mul_nonneg (sq_nonneg ε) hp2]
  have ht : Tendsto (fun ε => (∫ z, p z*v z ∂P) + ε*C/2) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z, p z*v z ∂P)) := by
    simpa using (show Continuous (fun ε => (∫ z, p z*v z ∂P) + ε*C/2) by fun_prop).continuousWithinAt
      (s := Ioi (0:ℝ)) (x := 0) |>.tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact hle ε he

#print axioms pair_lower

end Work

end
end Landau.Sharp
