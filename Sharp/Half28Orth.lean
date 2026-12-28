module
public import Sharp.BlurScore28
public import Sharp.SpeedLimit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Half

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {β : ℝ}

/-- For a score p, a variance-β Gaussian noise N and a velocity v
orthogonal to N, the adjusted field 2p+N/β has the same pairing
with v as 2p, and squared norm 1/β. -/
theorem orth {p N v : Ω → ℝ} {I : ℝ}
    (hp : MemLp p 2 P) (hn : MemLp N 2 P) (hv : MemLp v 2 P)
    (hb : 0 < β) (hI : Mean P I (fun x => p x^2))
    (hN : Mean P β (fun x => N x^2))
    (hc : Mean P (β*I) (fun x => -p x*N x))
    (hz : Mean P 0 (fun x => v x*N x)) :
    (2*∫ x, p x*v x ∂P)^2 ≤ β⁻¹*(∫ x, v x^2 ∂P) := by
  let q := fun x => 2*p x+β⁻¹*N x
  have hq : MemLp q 2 P := (hp.const_mul 2).add (hn.const_mul β⁻¹)
  have he : Mean P β⁻¹ (fun x => q x^2) := by
    apply ((((hI.scale 4).sub (hc.scale (4*β⁻¹))).add
      (hN.scale (β⁻¹^2))).change_value ?_).congr
    · intro x
      unfold q
      ring
    field_simp
    ring
  have h₀ : Mean P (∫ x, p x*v x ∂P) (fun x => p x*v x) :=
    ⟨hp.integrable_mul hv,rfl⟩
  have ha : Mean P (2*∫ x, p x*v x ∂P) (fun x => q x*v x) := by
    apply (((h₀.scale 2).add (hz.scale β⁻¹)).change_value (by ring)).congr
    intro x
    unfold q
    ring
  have hh := integral_mul_cauchy_schwarz hq hv
  rw [ha.value,he.value] at hh
  have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hh
  rw [sq_abs,mul_pow (Real.sqrt β⁻¹),Real.sq_sqrt (by positivity : 0 ≤ β⁻¹),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hs
  exact hs

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {Y : Ω → Space d} {v : Ω → ℝ}

theorem coordinate (hm : SecondMoments μ)
    (hy : MeasurePreserving Y P μ) (hb : 0 < β)
    (hv : MemLp v 2 P) (i : Fin d) :
    (2*∫ x, D i (logMix μ 1 β) (observe Y 1 x)*v x.1 ∂P.prod (normalNoise d β))^2 ≤
      β⁻¹*(∫ x, v x^2 ∂P) := by
  have := normalNoise_prob d hb
  have := prob_logMix μ 1 hb
  have ht := hm.prepared_mix_general 1 hb
  let Q := P.prod (normalNoise d β)
  have hf : MeasurePreserving Prod.fst Q P := measurePreserving_fst
  have hs : MeasurePreserving Prod.snd Q (normalNoise d β) := measurePreserving_snd
  have he := observe_law hy 1 hb
  have hI : Mean (law (logMix μ 1 β)) (info (logMix μ 1 β) i)
      (fun x => (D i (logMix μ 1 β) x)^2) :=
    ⟨(ht.score i).integrable_sq,(energy_eq _ _).symm⟩
  have hV : Mean P (∫ x, v x ∂P) v := ⟨hv.integrable (by norm_num),rfl⟩
  have hz : Mean Q 0 (fun x => v x.1*x.2 i) :=
    (hV.product (Blur.normal_first hb i)).change_value (mul_zero _)
  have hv' : Mean P (∫ x, v x^2 ∂P) (fun x => v x^2) := ⟨hv.integrable_sq,rfl⟩
  rw [← (hv'.preserving hf).value]
  exact orth ((ht.score i).comp_measurePreserving he)
    ((Blur.normal_mem hb i).comp_measurePreserving hs) (hv.comp_measurePreserving hf)
    hb (hI.preserving he) ((Blur.normal_square hb i).preserving hs)
    (Blur.score_noise_mean (by infer_instance) hm hy 1 hb i) hz

#print axioms orth
#print axioms coordinate

end Half

end
end Landau.Sharp
