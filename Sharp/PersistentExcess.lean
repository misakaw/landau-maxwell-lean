module
public import Sharp.LowerTime
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


/-- Fixed input and fixed positive lower time. Only the sample time
is allowed to change with the smoothing index. The strict margin is
uniform along the sequence. -/
def PersistentExcess (ν : Curve d) (δ k : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ x, lowerTime d δ < x ∧ x ≤ uniformTime ∧
    CoreWindow (regularPath ν n 0) x ∧ ActiveSlice ν x n ∧
    (d:ℝ)+k < sliceValue ν n x ∧ k + k^2/(d:ℝ) < sliceCost ν n x

theorem persistent_excess (hv : MomentFlow ν) (ht : 0 < t) (hl : t ≤ uniformTime)
    (hm : MinDiffusion (ν 0) δ) {k : ℝ} (hk : 1 < k)
    (h : (d:ℝ)+k < ScaledD ν t) : PersistentExcess ν δ k := by
  have hp := lt_trans zero_lt_one hk
  filter_upwards [persistent_cost hv ht hp.le h] with n hn
  obtain ⟨x,hx,hxt,hr,hv',hc⟩ := hn
  have hc₀ : 1+1/(d:ℝ) < sliceCost ν n x := by
    have hs := div_le_div_of_nonneg_right (pow_le_pow_left₀ zero_le_one hk.le 2)
      (Nat.cast_nonneg (α := ℝ) d)
    rw [one_pow] at hs
    linarith only [hk,hc,hs]
  obtain ⟨i,hi⟩ := active_axis hv hx n hr hc₀
  obtain ⟨hs,htr,_,_⟩ := physical_signed_source hv.dim hv hx.le n hr
  have hh := (Finset.single_le_sum (f := sourceTemperature ν n)
    (fun j _ => hs j) (Finset.mem_univ i)).trans_eq htr
  obtain ⟨hT,hZ⟩ := hot_load hv.dim (hs i) hh (load_range hv hx n i) hi
  have ha : ActiveSlice ν x n :=
    ⟨hr,by linarith only [hk,hv'],hc₀,i,hT,hZ,hi⟩
  have hw := ha.core hv hx (hxt.trans hl)
  exact ⟨x,core_lowerTime hv.dim (min_regular hv hm n) hw,hxt.trans hl,hw,ha,hv',hc⟩

theorem persistent_iff [NeZero d] (E : Experiment d) (hd : 2 ≤ d) :
    Twin.bestConstant d ≠ (d:ℝ)+1 ↔
    ∃ μ : Measure (Space d), Standard μ ∧ FewAtoms μ ∧ InteriorData μ ∧
      ∃ δ k, 0 < δ ∧ MinDiffusion μ δ ∧ 1 < k ∧ PersistentExcess (E.pathLaw μ) δ k := by
  constructor
  · intro hn
    obtain ⟨μ,hs,ha,hi,τ,hτ,hh⟩ := (interior_failure E hd).mp hn
    have := hs.prob
    obtain ⟨hv,he⟩ := E.velocity_solution hs hd
    obtain ⟨δ,hδ,hm⟩ := min_interior hv (he.symm ▸ hi)
    obtain ⟨k,hk,hk'⟩ := exists_between
      (show 1 < ScaledD (E.pathLaw μ) τ-(d:ℝ) by linarith only [hh])
    exact ⟨μ,hs,ha,hi,δ,k,hδ,he ▸ hm,hk,
      persistent_excess hv hτ.1 hτ.2.1 hm hk (by linarith only [hk'])⟩
  rintro ⟨μ,hs,_,_,δ,k,_,_,hk,hp⟩ he
  have := hs.prob
  obtain ⟨n,x,_,_,hw,_,hc,_⟩ := hp.exists
  have hu := sliceValue_le (E.velocity_solution hs hd).1 hw.1 n
  rw [he] at hu
  linarith only [hk,hc,hu]

#print axioms persistent_excess
#print axioms persistent_iff

end
end Landau.Sharp
