module
public import Sharp.Turn29CoolingDirect
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Turn

namespace Center.Cooling
open Landau.Sharp.Dual.Turn.Frame
variable {d n : ℕ} {x z M p : Space d} {f : Scalar d} {i j k : Fin d}
  {ν : Curve d} {t s a b T r P : ℝ}

def tax (k : Fin d) (p z : Space d) (P c B T : ℝ) :=
  (1/order d)*(c/2)^2*(Real.exp (-2*T)^2*pairs k (label p z) +
    P*duration T*(B+angular k z))


variable {H : ℝ → Space d} {B : ℝ}

/-- A centered bound for the whole transverse rotation term. It applies
to a point source. Only moment equations for polynomials are used. -/
theorem expenditure (h : Given H ν k z T B) (ht : 0 ≤ T)
    (hp : ∀ l, 0 < p l) (hP : ∀ l, p l ≤ P)
    (hf : Poly n f) (c : ℝ) :
    0 ≤ tax k p z P c B T + ∫ x, debit k p c f x ∂ν T := by
  have hq := order_pos h.dim
  have hP₀ := lt_of_lt_of_le (hp k) (hP k)
  have := h.prob T ht
  have hh := family_bound h ht p P (c/2) (f:=turns f) (fun a => hf.spin a.1 a.2)
  have hd := (h.law.integrable (debit_poly k p c hf) T ht).const_mul (P*order d)
  let L := P*((c/2)^2*Real.exp (-2*T)^2*pairs k (label p z))
  have hu := integral_mono (h.law.integrable (energy_poly k p z P c T hf) T ht)
    (hd.add (integrable_const L))
    (show ∀ x, _ from fun x => terminal_point h.dim hp hP k z x c T f)
  simp only [Pi.add_apply] at hu
  rw [integral_add hd (integrable_const L),integral_const,probReal_univ,one_smul,
    integral_const_mul] at hu
  apply le_of_mul_le_mul_left _ (mul_pos hP₀ hq)
  rw [mul_zero,mul_add,tax]
  have he : P*order d*((1/order d)*(c/2)^2*(Real.exp (-2*T)^2*pairs k (label p z) +
      P*duration T*(B+angular k z))) = duration T*((P*(c/2))^2*(B+angular k z)) + L := by
    unfold L
    field_simp
    ring
  rw [he]
  unfold total at hh
  linarith only [hu,hh]

#print axioms expenditure


/-- The coefficient of the transverse second moment has the factor
exp(-4t). All remaining terms carry 1/(d−1) or 1/d. -/
def rent (d : ℕ) (δ l P c t : ℝ) :=
  c^2/2*(order d-1)*δ*(Real.exp (-2*t)^2*l + P*duration t*(8/order d+4*δ/(d:ℝ)))

theorem tax_eq {l : ℝ} (hp : ∀ i, i ≠ k → p i = l) (z : Space d)
    (P c B t : ℝ) :
    tax k p z P c B t =
      ((1/order d)*(c/2)^2*(Real.exp (-2*t)^2*(2*l*(order d-1))+
        P*duration t*4*(1/order d)*(4*(order d-1))))*transverse k z +
      (1/order d)*(c/2)^2*P*duration t*B := by
  rw [tax,label_eq hp,angular]
  ring

variable {ι : Type*} [Fintype ι] {A : Cloud ι d}

theorem pool_tax (hd : 2 ≤ d) (hs : Standard A.start)
    {l : ℝ} (hp : ∀ i, i ≠ k → p i = l) (P c t : ℝ) :
    (∑ a, A.p a * tax k p (A.z a) P c (spread d (diffusivity A.start k)) t) =
      rent d (diffusivity A.start k) l P c t := by
  have hq := order_pos hd
  simp only [tax_eq hp,mul_add (A.p _),Finset.sum_add_distrib]
  rw [← Finset.sum_mul,A.total,one_mul]
  conv_lhs =>
    lhs
    enter [2,i]
    rw [mul_left_comm]
  rw [← Finset.mul_sum,cloud_sum hd A hs,rent,spread]
  field_simp
  ring

#print axioms pool_tax

section
open SplitHeat

variable [NeZero d] {ι : Type*} [Fintype ι] {B : Cloud ι d} {G : Profile}
  {A : Scheme d} {K : Fin d → Fin d → ℝ → ℝ} {F : ℝ → Scalar d}

def priceAt (A : Scheme d) (B : Cloud ι d) (k : Fin d) (j : ι) (P t : ℝ) :=
  tax k (A.p t) (B.z j) P (A.c t) (spread d (diffusivity B.start k)) t

theorem debit_bound {j' : ι} (h : Ready A k T) (hv : Trace A (tagFlow B j') k T K)
    (hs : Standard B.start) (hm : A.M = prescribed B.start)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    (hF : Factors d) (ht : t ∈ Ioc 0 T)
    (hP : ∀ l, A.p t l ≤ P) (hf : Poly n f) :
    0 ≤ priceAt A B k j' P t + ∫ x, debit k (A.p t) (A.c t) f x ∂tagFlow B j' t := by
  have hu := restrict h.valid ht.2
  refine expenditure (H:=A.M) ⟨hu.dim,hF,hv.law,hv.prob, System.curve_zero _ _,
    hu.continuous_M,hu.positive,?_⟩ ht.1.le (h.valid.weights t (Ioc_subset_Icc_self ht)) hP hf (A.c t)
  intro s h
  rw [hm]
  exact contrast_bound hu.dim hs hk h.1

def fareAt (G : Profile) (A : Scheme d) (B : Cloud ι d) (j : ι) (k : Fin d) (P t : ℝ) :=
  G.billAt A k t (Velocity.diagonal (tagFlow B j t)) +
    (fee k (A.p t) (A.c t) (G.diff t) (info (tagLogKernel B 0 t j)) +
      G.charge A k t + priceAt A B k j P t) +
    2*G.κ * Ray.change B.start (B.z j) (Shift.off k (B.z j)) t (quad (A.q t)) 1

theorem step (h : G.Valid A T) (hv : Ready A k T) (hs : Standard B.start)
    (hr : Rich B.start) (hm : A.M = prescribed B.start) (j : ι)
    (hx : Trace A (tagFlow B j) k T K)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    (hF : Factors d) (hP : ∀ l, A.p t l ≤ P)
    (ha : 0 ≤ a) (hb : b ≤ T) (hn : 2 ≤ n)
    (hf : Running A.M a b (source hn A.q) F) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => G.value A B.start (B.z j) (Shift.off k (B.z j)) k s (F s))
      (G.velocity A B.start (B.z j) (Shift.off k (B.z j)) k t (F t)) t ∧
    0 ≤ G.velocity A B.start (B.z j) (Shift.off k (B.z j)) k t (F t) +
      fareAt G A B j k P t := by
  have ht' : t ∈ Ioc 0 T := ⟨ha.trans_lt ht.1,ht.2.le.trans hb⟩
  have hu : Icc a b ⊆ Ici 0 := fun _ hx => ha.trans hx.1
  have hj := h.transport hv.valid k hn hf ha hb (Ioo_subset_Icc_self ht)
  constructor
  · have hd := (hj.integrate hx.law hu (Ioo_subset_Icc_self ht) ht'.1).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    rw [hm] at hf
    exact hd.sub ((Ray.action_rate hv.valid.dim hs hr ha hn hf (B.z j)
      (Shift.off k (B.z j)) ht).const_mul _)
  have hh := bound h hv ht' hx (hr.tail (B.z j) t ht'.1)
    (I:=info (tagLogKernel B 0 t j))
    (fun i _ {_} {_} hg => Profile.actual hv.valid.dim hs hr ht'.1 j i hg) (hf.1 t)
    (debit_bound hv hx hs hm hk hF ht' hP (hf.1 t))
    (hx.law.integrable hj.poly.choose_spec _ ht'.1.le)
  unfold Profile.velocity fareAt Ray.expect
  unfold tagFlow at hh ⊢
  linarith only [hh]

#print axioms step
end

open SplitHeat
variable [NeZero d] {ι : Type*} [Fintype ι] {B : Cloud ι d} {G : Profile}
    {A : Scheme d} {K : ι → Fin d → Fin d → ℝ → ℝ} {C P' : ℝ → ℝ}

structure Account (G : Profile) (A : Scheme d) (B : Cloud ι d) (k : Fin d) (T : ℝ)
    (P : ℝ → ℝ) (C : ℝ → ℝ) : Prop where
  initial : G.toGauge.start (A.p 0) B.start k ≤ C 0
  cont : ContinuousOn C (Icc 0 T)
  cover : ∀ t ∈ Ioc 0 T, ∃ r, HasDerivAt C r t ∧
    (∑ i, B.p i * fareAt G A B i k (P t) t) ≤ r

theorem segment {P : ℝ → ℝ} (h : G.Valid A T) (hv : Ready A k T) (hs : Standard B.start)
    (hr : Rich B.start) (hm : A.M = prescribed B.start)
    (hx : ∀ i, Trace A (tagFlow B i) k T (K i))
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    (hF : Factors d) (hP : ∀ t ∈ Ioc 0 T, ∀ l, A.p t l ≤ P t)
    (hc : Account G A B k T P C) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hn : 2 ≤ n) (F : ι → ℝ → Scalar d)
    (hf : ∀ i, Running A.M a b (source hn A.q) (F i)) :
    G.total A B k C a (fun i => F i a) ≤ G.total A B k C b (fun i => F i b) := by
  apply Scheme.rise (f:=fun t => G.total A B k C t (fun i => F i t)) hab
  · apply (hc.cont.mono (Icc_subset_Icc ha hb)).add
    exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      (Profile.along_cont h hv hs hr hm (z:=B.z i) (Shift.off k (B.z i)) (hx i) ha hb hn (hf i))
  intro t ht
  have ht' : t ∈ Ioc 0 T := ⟨ha.trans_lt ht.1,ht.2.le.trans hb⟩
  obtain ⟨r,hr',he⟩ := hc.cover t ht'
  have hj (i : ι) := step h hv hs hr hm i (hx i) hk hF (hP t ht') ha hb hn (hf i) ht
  refine ⟨_,hr'.add (HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (hj i).1.const_mul (B.p i))),?_⟩
  have hi := Finset.sum_nonneg (s:=Finset.univ) fun i _ =>
    mul_nonneg (B.positive i).le (hj i).2
  simp only [mul_add,Finset.sum_add_distrib] at hi he
  linarith only [hi,he]

theorem polynomial {P : ℝ → ℝ} (h : G.Valid A T) (hv : Ready A k T) (hs : Standard B.start)
    (hr : Rich B.start) (hm : A.M = prescribed B.start)
    (hx : ∀ i, Trace A (tagFlow B i) k T (K i))
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    (hF : Factors d) (hP : ∀ t ∈ Ioc 0 T, ∀ l, A.p t l ≤ P t)
    (hc : Account G A B k T P C) (ht : 0 ≤ T) (f : ι → Scalar d)
    (hf : ∀ i, Poly n (f i)) :
    0 ≤ G.total A B k C T f := by
  have hn : 2 ≤ max 2 n := le_max_left _ _
  refine propagate (Q:=source hn A.q) (source_cont hn hv.valid.continuous_q) ht
    hv.valid.continuous_M (fun t g => 0 ≤ G.total A B k C t g) ?_ ?_ f
    (fun i => (hf i).mono (le_max_right _ _))
  · exact fun g hg => Profile.total_zero h hv.valid ht B hc.initial g hg
  exact fun _ _ ha hab hb F hg hu =>
    hu.trans (segment h hv hs hr hm hx hk hF hP hc ha hab hb hn F hg)

#print axioms polynomial

def cost (G : Profile) (A : Scheme d) (μ : Measure (Space d)) (k : Fin d)
    (l P t : ℝ) (I : Space d) :=
  G.billAt A k t (clockTemp μ t) +
    (fee k (A.p t) (A.c t) (G.diff t) I + G.charge A k t +
      rent d (diffusivity μ k) l P (A.c t) t) +
    2*G.κ * (∑ i, A.q t i * Ray.Jpool μ k t i)

theorem pooled (G : Profile) (A : Scheme d) (hv : MomentFlow ν)
    (he : ν 0 = B.start) (hr : Rich B.start)
    {l : ℝ} (hl : ∀ i, i ≠ k → A.p t i = l) (P : ℝ) (ht : 0 < t) :
    (∑ i, B.p i * fareAt G A B i k P t) =
      cost G A B.start k l P t (tagInfo B (tagLogKernel B 0 t)) := by
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  unfold fareAt cost Profile.billAt priceAt
  have hh := pooled_bill B.total (fun i => Velocity.diagonal (tagFlow B i t))
    A.L (A.M t) (G.N A k t) (A.p t) (A.c t) (A.u t)
  rw [tag_pool hv he ht] at hh
  simp only [mul_add (B.p _),Finset.sum_add_distrib,mul_left_comm (B.p _) (2*G.κ)]
  rw [hh,pool_fee,← Finset.sum_mul,B.total,one_mul,pool_tax hv.dim hs hl,← Finset.mul_sum,
    Ray.pool_change_quad_eq_Jpool B hv.dim hs hr k (A.q t) t ht.le]

theorem account (h : A.Valid T) (hv : MomentFlow ν) (he : ν 0 = B.start) (hr : Rich B.start)
    {l P : ℝ → ℝ} (hl : ∀ t ∈ Ioc 0 T, ∀ i, i ≠ k → A.p t i = l t)
    {δ : ℝ} (hm : MinDiffusion B.start δ)
    (h₀ : G.toGauge.start (A.p 0) B.start k ≤ C 0)
    (hC : ContinuousOn C (Icc 0 T))
    (hD : ∀ s ∈ Ioc 0 T, ∃ r, HasDerivAt C r s ∧
      cost G A B.start k (l s) (P s) s (chordInfo B.start δ ((d:ℝ)/order d) s) ≤ r) :
    Account G A B k T P C := by
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  refine ⟨h₀,hC,fun s hs' => ?_⟩
  obtain ⟨r,hr',hh⟩ := hD s hs'
  refine ⟨r,hr',?_⟩
  rw [pooled G A hv he hr (hl s hs') _ hs'.1]
  have hfe := fee_mono (k:=k) h.dim (h.weights s (Ioc_subset_Icc_self hs') k).le
    (fun i _ => Delta.chord_bound hv.dim hs hm hs'.1 i) (A.c s) (G.diff s)
  refine le_trans ?_ hh
  unfold cost
  exact add_le_add (add_le_add le_rfl (add_le_add (add_le_add hfe le_rfl) le_rfl)) le_rfl

#print axioms pooled
#print axioms account

theorem of_factors (hF : Factors d) {X : Delta.Clock} (hX : X.Valid t)
    (hd : 2 ≤ d) (hr : Rich B.start)
    (hv : MomentFlow ν) (he : ν 0 = B.start) (ht : 0 < t)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    {p : Space d} (hp : ∀ i, 0 < p i) (hl : Level k p)
    (h : G.Valid (X.scheme B.start k p t) t)
    {δ : ℝ} (hm : MinDiffusion B.start δ)
    {l P : ℝ → ℝ}
    (hl' : ∀ s ∈ Ioc 0 t, ∀ i, i ≠ k → evolve p t s i = l s)
    (hP : ∀ s ∈ Ioc 0 t, ∀ i, evolve p t s i ≤ P s)
    (h₀ : G.toGauge.start (evolve p t 0) B.start k ≤ C 0)
    (hC : ContinuousOn C (Icc 0 t))
    (hD : ∀ s ∈ Ioc 0 t, ∃ r, HasDerivAt C r s ∧
      cost G (X.scheme B.start k p t) B.start k (l s) (P s) s
        (chordInfo B.start δ ((d:ℝ)/order d) s) ≤ r) :
    G.Terminal (X.scheme B.start k p t) B k t C := by
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  have hy := X.ready hX hd hs hp hl
  refine ⟨hd,hs,hr,ht,hX.positive _ ⟨ht,le_rfl⟩,rfl,
    hy.valid.weights _ ⟨ht.le,le_rfl⟩,?_⟩
  exact fun f hf => polynomial h hy hs hr rfl (X.trace hd hs hr hk hp t) hk hF hP
    (account hy.valid hv he hr hl' hm h₀ hC hD) ht.le f hf

#print axioms of_factors

theorem physical {X : Delta.Clock} (hX : X.Valid t)
    (hd : 2 ≤ d) (hr : Rich B.start)
    (hv : MomentFlow ν) (he : ν 0 = B.start) (ht : 0 < t)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    {p : Space d} (hp : ∀ i, 0 < p i) (hl : Level k p)
    (h : G.Valid (X.scheme B.start k p t) t)
    {δ : ℝ} (hm : MinDiffusion B.start δ)
    {l P : ℝ → ℝ}
    (hl' : ∀ s ∈ Ioc 0 t, ∀ i, i ≠ k → evolve p t s i = l s)
    (hP : ∀ s ∈ Ioc 0 t, ∀ i, evolve p t s i ≤ P s)
    (h₀ : G.toGauge.start (evolve p t 0) B.start k ≤ C 0)
    (hC : ContinuousOn C (Icc 0 t))
    (hD : ∀ s ∈ Ioc 0 t, ∃ r, HasDerivAt C r s ∧
      cost G (X.scheme B.start k p t) B.start k (l s) (P s) s
        (chordInfo B.start δ ((d:ℝ)/order d) s) ≤ r) :
    G.Terminal (X.scheme B.start k p t) B k t C := by
  exact of_factors (factors hd) hX hd hr hv he ht hk hp hl h hm hl' hP h₀ hC hD
#print axioms physical

end Center.Cooling
end Turn
end Dual
end
end Landau.Sharp
