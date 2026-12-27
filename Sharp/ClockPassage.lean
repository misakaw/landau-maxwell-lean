module
public import Sharp.ClockObservable
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable [NeZero d]
variable {f : Space d → Space d → Space d → ℝ} {G : Space d → ℝ}

def clockTest (E : Experiment d) (μ : Measure (Space d)) (a b : ℝ)
    (f : Space d → Space d → Space d → ℝ) (p : World d) :=
  f p.2 (clockPosition E μ a p) (clockPosition E μ b p)

/-- Fatou in each section, after adding an observable whose limiting
integral is known to be exact. -/
theorem clock_pass_section (E : Experiment d) (hd : 2 ≤ d)
    (ha : 0 < a) (hb : 0 < b) (z : Space d)
    (hc : Continuous (fun p : Space d × Space d => f z p.1 p.2))
    (hp : ∀ x y, 0 ≤ r2 x+r2 y+r2 z+f z x y)
    (hl : Tendsto (fun n => clockObs μ z a b (f z) n (n+1)) refineNat (𝓝 (G z))) :
    (∫ w, r2 (clockPosition E μ a (w,z)) + r2 (clockPosition E μ b (w,z)) +
      r2 z + clockTest E μ a b f (w,z) ∂E.P) ≤
        clockGram μ z a a + clockGram μ z b b + r2 z + G z := by
  let Y (u : ℝ) (x : Records d) := evalFrame ((clock_affine μ u).readFrame 1 x) z
  have hy (u : ℝ) : Cylinder (Y u) :=
    (((clock_affine μ u).frame_cylinder 1).pair (Cylinder.const z)).comp evalFrame_cont
  let F := fun x => r2 (Y a x) + r2 (Y b x) + r2 z + f z (Y a x) (Y b x)
  have hf : Cylinder F := ((hy a).pair (hy b)).comp (T := fun p =>
    r2 p.1 + r2 p.2 + r2 z + f z p.1 p.2)
    ((((smooth_r2.continuous.comp continuous_fst).add
      (smooth_r2.continuous.comp continuous_snd)).add continuous_const).add hc)
  have hu := (((clockProduct_limit hd μ z ha ha).add
    (clockProduct_limit hd μ z hb hb)).add_const (r2 z)).add hl
  refine (E.bound hf (fun _ => hp _ _) hu (Eventually.of_forall fun n => ?_)).2
  let X := clockSample μ z a n (n+1)
  let Z := clockSample μ z b n (n+1)
  have hj : Past (n+1) (fun w => (X w,Z w)) :=
    (iterate_past _ _ _).pair (iterate_past _ _ _)
  have ht : tick n 1 = n+1 := grid_end zero_lt_one n
  have he (w : Seed d) : F (record n w) = r2 (X w) + r2 (Z w) + r2 z + f z (X w) (Z w) := by
    simp only [F,Y,System.Affine.frame_sample,ht,X,Z,clockSample]
  simp_rw [he]
  refine ⟨(hj.comp (fun p => r2 p.1+r2 p.2+r2 z+f z p.1 p.2)).int,le_of_eq ?_⟩
  have hi := hj.comp (fun p => r2 p.1)
  have hk := hj.comp (fun p => r2 p.2)
  rw [integral_add (hj.comp (fun p => r2 p.1+r2 p.2+r2 z)).int
    (hj.comp (fun p => f z p.1 p.2)).int,
    integral_add (hj.comp (fun p => r2 p.1+r2 p.2)).int (integrable_const (r2 z)),
    integral_add hi.int hk.int,integral_const,probReal_univ,one_smul]
  simp only [clockProduct,clockDot_self]
  rfl

omit [NeZero d] in
theorem clock_gram_mean (hs : Standard μ) (a b : ℝ) :
    Mean μ ((d:ℝ)-clockDeficit μ a b) (fun z => clockGram μ z a b) := by
  have := hs.prob
  have hh := ((Mean.const (μ := μ) (d:ℝ)).add
    ((hs.total.sub (Mean.const (μ := μ) (d:ℝ))).scale (Real.exp (-clockRate a b)))).sub
    (Mean.const (μ := μ) (clockDeficit μ a b))
  exact hh.change_value (by ring)

theorem clock_pass_upper (E : Experiment d) (hv : MomentFlow ν) (he : ν 0 = μ)
    (ha : 0 < a) (hb : 0 < b)
    (hc : ∀ z, Continuous (fun p : Space d × Space d => f z p.1 p.2))
    (hp : ∀ z x y, 0 ≤ r2 x+r2 y+r2 z+f z x y)
    (hl : ∀ z, Tendsto (fun n => clockObs μ z a b (f z) n (n+1)) refineNat (𝓝 (G z)))
    {c : ℝ} (hg : Mean μ c G) (hi : Integrable (clockTest E μ a b f) (E.P.prod μ)) :
    (∫ p, clockTest E μ a b f p ∂E.P.prod μ) ≤ c := by
  have hs : Standard μ := he ▸ hv.normal 0 le_rfl
  have := hs.prob
  have ha' := clock_gram_mean hs a a
  have hb' := clock_gram_mean hs b b
  rw [clockDeficit_self hv.dim hs ha.le,sub_zero] at ha'
  rw [clockDeficit_self hv.dim hs hb.le,sub_zero] at hb'
  have hn := (((ha'.add hb').add hs.total).add hg)
  have hx := (hv.normal a ha.le).total.preserving (clock_law E hv he ha)
  have hy := (hv.normal b hb.le).total.preserving (clock_law E hv he hb)
  have hz := hs.total.preserving (measurePreserving_snd (μ := E.P) (ν := μ))
  have hj := ((hx.add hy).add hz).add (show Mean (E.P.prod μ)
    (∫ p, clockTest E μ a b f p ∂E.P.prod μ) (clockTest E μ a b f) from ⟨hi,rfl⟩)
  apply le_of_add_le_add_left (a := (d:ℝ)+d+d)
  rw [← hj.value,← hn.value,integral_prod_symm _ hj.integrable]
  exact integral_mono hj.integrable.integral_prod_right hn.integrable fun z =>
    clock_pass_section E hv.dim ha hb z (hc z) (hp z) (hl z)

theorem clock_pass (E : Experiment d) (hv : MomentFlow ν) (he : ν 0 = μ)
    (ha : 0 < a) (hb : 0 < b)
    (hc : ∀ z, Continuous (fun p : Space d × Space d => f z p.1 p.2))
    (hp : ∀ z x y, |f z x y| ≤ r2 x+r2 y+r2 z)
    (hl : ∀ z, Tendsto (fun n => clockObs μ z a b (f z) n (n+1)) refineNat (𝓝 (G z)))
    {c : ℝ} (hg : Mean μ c G) (hi : Integrable (clockTest E μ a b f) (E.P.prod μ)) :
    Mean (E.P.prod μ) c (clockTest E μ a b f) := by
  refine ⟨hi,le_antisymm (clock_pass_upper E hv he ha hb hc ?_ hl hg hi) ?_⟩
  · exact fun z x y => by linarith only [(abs_le.mp (hp z x y)).1]
  have h := clock_pass_upper (f := fun z x y => -f z x y) (G := fun z => -G z)
    E hv he ha hb (fun z => (hc z).neg)
    (fun z x y => by linarith only [(abs_le.mp (hp z x y)).2])
    (fun z => by simpa only [clockObs,integral_neg] using (hl z).neg) (c := -c)
    ⟨hg.integrable.neg,by rw [integral_neg,hg.value]⟩ hi.neg
  unfold clockTest at *
  rw [integral_neg] at h
  exact neg_le_neg_iff.mp h

#print axioms clock_pass

end
end Landau.Sharp
