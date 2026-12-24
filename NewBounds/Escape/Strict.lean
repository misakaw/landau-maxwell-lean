module

public import Landau.SupremumResult
public import Landau.LinearMixture
public import Landau.DynamicsGraph
public import Landau.DynamicsEndpoint
public import Landau.TaggedScaling

@[expose] public section

namespace Landau.Velocity

open MeasureTheory Set Filter Topology
open Atom Walk
open scoped ENNReal RealInnerProductSpace SchwartzMap ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! Algebraic strictness of the anisotropic Cramér value. The analytic
construction of the escaping three-atom family is added below. -/

def escapeS (t : ℝ) := 1 - Real.exp (-2*t)
def escapeNu (d : ℕ) := 2*(d:ℝ)/(order d)
def escapeKappa (d : ℕ) := 4*(d:ℝ)/(order d)
def escapeR (d : ℕ) (t : ℝ) := Real.exp (-escapeKappa d * t)
def escapeEll (d : ℕ) (t : ℝ) := (order d) *
  (Real.exp (-(2+escapeNu d)*t) - escapeR d t)

variable {t : ℝ}

theorem escape_ratio_bounds (d : ℕ) (hd : 2 ≤ d) (ht : 0 < t) :
    0 < escapeR d t ∧ escapeR d t < escapeEll d t / escapeS t ∧
      escapeEll d t / escapeS t < 1 := by
  have hq : 0 < order d := order_pos hd
  have hnu : 0 < escapeNu d := by
    unfold escapeNu
    positivity
  have hk : escapeKappa d - (2 + escapeNu d) = 2 / order d := by
    unfold escapeKappa escapeNu
    field_simp [hq.ne']
    unfold order
    ring
  have harg : -(2 + escapeNu d) * t =
      (-escapeKappa d * t) + (2 / order d) * t := by rw [← hk]; ring
  have hexp : Real.exp (-(2 + escapeNu d) * t) =
      escapeR d t * Real.exp ((2 / order d) * t) := by
    rw [harg, Real.exp_add, escapeR]
  have hδ : 0 < (2 / order d) * t := by positivity
  have hlin : 2*t < order d * (Real.exp ((2 / order d)*t) - 1) := by
    have h := Real.add_one_lt_exp (ne_of_gt hδ)
    have h' : (2 / order d) * t < Real.exp ((2 / order d)*t) - 1 := by linarith
    have hm := mul_lt_mul_of_pos_left h' hq
    have hmul : order d * ((2 / order d) * t) = 2*t := by
      field_simp [hq.ne']
    nlinarith
  have halpha : 2 < 2 + escapeNu d := by linarith
  have hExpCmpAlpha : Real.exp (-(2 + escapeNu d)*t) < Real.exp (-2*t) := by
    apply Real.exp_strictMono
    nlinarith
  have hsmall : escapeS t < 2*t := by
    unfold escapeS
    have h := Real.add_one_lt_exp (show -2*t ≠ 0 by linarith)
    linarith
  have h2t_exp : 2*t < Real.exp (2*t) - 1 := by
    have h := Real.add_one_lt_exp (show 2*t ≠ 0 by linarith)
    linarith
  have hlarge : 2*t*Real.exp (-2*t) < escapeS t := by
    have hprod : Real.exp (2*t) * Real.exp (-2*t) = 1 := by
      rw [← Real.exp_add, show 2*t + -2*t = 0 by ring, Real.exp_zero]
    have hm := mul_lt_mul_of_pos_right h2t_exp (Real.exp_pos (-2*t))
    have he : (Real.exp (2*t)-1) * Real.exp (-2*t) = escapeS t := by
      unfold escapeS
      rw [sub_mul,hprod]
      ring
    rw [he] at hm
    simpa [mul_comm] using hm
  have hR : escapeR d t = Real.exp (-(2 + escapeNu d)*t) *
      Real.exp (-(2 / order d)*t) := by
    rw [escapeR, ← Real.exp_add]
    congr 1
    rw [← hk]
    ring
  have hEllExp : escapeEll d t = order d *
      (escapeR d t * (Real.exp ((2 / order d)*t)-1)) := by
    unfold escapeEll
    rw [hexp]
    ring
  have hEllFact : escapeEll d t = order d *
      (Real.exp (-(2 + escapeNu d)*t) *
        (1 - Real.exp (-(2 / order d)*t))) := by
    unfold escapeEll
    rw [hR]
    ring
  have hrpos : 0 < escapeR d t := Real.exp_pos _
  have hspos : 0 < escapeS t := by
    unfold escapeS
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hell_gt_sr : escapeS t * escapeR d t < escapeEll d t := by
    rw [hEllExp]
    calc
      escapeS t * escapeR d t < (2*t) * escapeR d t :=
        mul_lt_mul_of_pos_right hsmall hrpos
      _ < (order d * (Real.exp ((2 / order d)*t)-1)) * escapeR d t :=
        mul_lt_mul_of_pos_right hlin hrpos
      _ = order d * (escapeR d t * (Real.exp ((2 / order d)*t)-1)) := by ring
  have hsmallExp : 1 - Real.exp (-(2 / order d)*t) < (2 / order d)*t := by
    have h := Real.add_one_lt_exp (show -(2 / order d)*t ≠ 0 by linarith)
    linarith
  have hell_lt : escapeEll d t < escapeS t := by
    rw [hEllFact]
    calc
      order d * (Real.exp (-(2 + escapeNu d)*t) *
          (1 - Real.exp (-(2 / order d)*t))) <
        order d * (Real.exp (-(2 + escapeNu d)*t) * ((2 / order d)*t)) := by
          exact mul_lt_mul_of_pos_left
            (mul_lt_mul_of_pos_left hsmallExp (Real.exp_pos _)) hq
      _ = (2*t) * Real.exp (-(2 + escapeNu d)*t) := by
          field_simp [hq.ne']
      _ < (2*t) * Real.exp (-2*t) :=
          mul_lt_mul_of_pos_left hExpCmpAlpha (by positivity)
      _ < escapeS t := hlarge
  have hRatioLow : escapeR d t < escapeEll d t / escapeS t := by
    apply (lt_div_iff₀ hspos).2
    simpa [mul_comm] using hell_gt_sr
  have hRatioHigh : escapeEll d t / escapeS t < 1 := (div_lt_one hspos).2 hell_lt
  exact ⟨hrpos,hRatioLow,hRatioHigh⟩

theorem anisotropic_cmi_gap {q r x : ℝ} (hq : 0 < q) (hr : 0 ≤ r)
    (hrx : r < x) (hx : x < 1) :
    (1-r)/(1-x) + q*(1+r/q)/(1+x/q) - (q+1) > 0 := by
  have hx0 : 0 < x := lt_of_le_of_lt hr hrx
  have h1 : 0 < 1-x := sub_pos.mpr hx
  have h2 : 0 < q+x := add_pos_of_pos_of_nonneg hq hx0.le
  have heq : (1-r)/(1-x) + q*(1+r/q)/(1+x/q) - (q+1) =
      (q+1)*x*(x-r)/((1-x)*(q+x)) := by
    field_simp [hq.ne', h1.ne', h2.ne']
    ring
  rw [heq]
  positivity

theorem anisotropic_cmi_gap_scaled {d q s ell r : ℝ} (hq : 0 < q)
    (hd : d = q+1) (hs : 0 < s) (hr : 0 ≤ r)
    (hxs : r < ell/s) (hx1 : ell/s < 1) :
    (1-r)/(s-ell) + q*(1+r/q)/(s+ell/q) - d > d*(1-s)/s := by
  have hsub : (1-r)/(1-ell/s) + q*(1+r/q)/(1+(ell/s)/q) - (q+1) > 0 :=
    anisotropic_cmi_gap hq hr hxs hx1
  have hs1 : 0 < s⁻¹ := inv_pos.mpr hs
  have hratio :
      (1-r)/(s-ell) + q*(1+r/q)/(s+ell/q) - d - d*(1-s)/s =
        s⁻¹ * ((1-r)/(1-ell/s) + q*(1+r/q)/(1+(ell/s)/q) - (q+1)) := by
    rw [hd]
    field_simp [hs.ne']
    ring
  have hpositive :
      (1-r)/(s-ell) + q*(1+r/q)/(s+ell/q) - d - d*(1-s)/s > 0 := by
    rw [hratio]
    exact mul_pos hs1 hsub
  linarith

/-! A normalized three atom approximation with one atom at the origin.
The two outer atoms carry a fixed energy while their total mass vanishes. -/

def escapeEta (n : ℕ) : ℝ := 1 / ((n:ℝ)+2)^2

theorem escape_eta_bounds (n : ℕ) : 0 < escapeEta n ∧ escapeEta n < 1 := by
  constructor
  · unfold escapeEta
    positivity
  · unfold escapeEta
    have hp : 0 < (n:ℝ)+2 := by positivity
    have hn2 : 1 < ((n:ℝ)+2)^2 := by nlinarith [sq_pos_of_pos hp]
    exact (div_lt_one (by positivity)).2 hn2

def escapeAmplitude (d : ℕ) (n : ℕ) : ℝ :=
  Real.sqrt (d:ℝ) * ((n:ℝ)+2)

def escapeAxis (d : ℕ) (a : ℝ) : Space d :=
  fun i => if i.val = 0 then a else 0

private theorem fin3_sum {α : Type*} [AddCommMonoid α] (F : Fin 3 → α) :
    (∑ j, F j) = F 0 + F 1 + F 2 := by
  rw [Fin.sum_univ_succ]
  have h : (∑ i : Fin 2, F i.succ) = F 1 + F 2 := by
    rw [Fin.sum_univ_succ]
    simp
  rw [h]
  abel

private theorem escapeAxis_r2 (d : ℕ) (hd : 0 < d) (a : ℝ) :
    r2 (escapeAxis d a) = a^2 := by
  let i₀ : Fin d := ⟨0, hd⟩
  unfold r2
  rw [Finset.sum_eq_single i₀ (fun j _ hji => ?_) (by simp)]
  · simp [escapeAxis, i₀]
  · have hj : j.val ≠ 0 := by
      intro hz
      apply hji
      exact Fin.ext hz
    simp [escapeAxis, hj]

def escapeCloud (d : ℕ) (hd : 2 ≤ d) (n : ℕ) : Atom.Cloud (Fin 3) d where
  z := fun j =>
    if j.val = 0 then 0 else if j.val = 1 then
      escapeAxis d (escapeAmplitude d n) else -escapeAxis d (escapeAmplitude d n)
  p := fun j => if j.val = 0 then 1 - escapeEta n else escapeEta n / 2
  distinct := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals
      first | rfl | (
        have hz := congrFun hij (⟨0, by omega⟩ : Fin d)
        simp [escapeAxis] at hz
        have hp : 0 < escapeAmplitude d n := by
          unfold escapeAmplitude
          have hdp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
          positivity
        nlinarith [hz, hp])
  positive := by
    intro i
    fin_cases i
    · exact sub_pos.mpr (escape_eta_bounds n).2
    · exact half_pos (escape_eta_bounds n).1
    · exact half_pos (escape_eta_bounds n).1
  total := by
    rw [fin3_sum]
    change (1 - escapeEta n) + escapeEta n / 2 + escapeEta n / 2 = 1
    ring

theorem escape_eta_amplitude (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    escapeEta n * escapeAmplitude d n ^ 2 = (d:ℝ) := by
  have hD : 0 ≤ (d:ℝ) := by positivity
  have hsq : Real.sqrt (d:ℝ)^2 = (d:ℝ) := Real.sq_sqrt hD
  unfold escapeEta escapeAmplitude
  rw [mul_pow, hsq]
  have hn : (n:ℝ)+2 ≠ 0 := by positivity
  field_simp [hn]

theorem escapeCloud_standard (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    Standard (escapeCloud d hd n).start := by
  let A := escapeCloud d hd n
  let i₀ : Fin d := ⟨0, by omega⟩
  have hη := escape_eta_bounds n
  have ha : 0 < escapeAmplitude d n := by
    unfold escapeAmplitude
    positivity
  have hcov := escape_eta_amplitude d hd n
  have hneg : r2 (-escapeAxis d (escapeAmplitude d n)) = escapeAmplitude d n ^ 2 := by
    calc
      r2 (-escapeAxis d (escapeAmplitude d n)) =
          r2 (escapeAxis d (-escapeAmplitude d n)) := by
            congr 1
            ext i
            by_cases hi : i.val = 0 <;> simp [escapeAxis, hi]
      _ = (-escapeAmplitude d n) ^ 2 := escapeAxis_r2 d (by omega) _
      _ = escapeAmplitude d n ^ 2 := by ring
  refine ⟨A.start_second, inferInstance, ?_, ?_, ?_⟩
  · intro i
    rw [firstMoment, A.integral_start]
    by_cases hi : i = i₀
    · subst i
      rw [fin3_sum]
      simp [A, escapeCloud, escapeAxis]
    · have hival : i.val ≠ 0 := by
        intro hz
        apply hi
        exact Fin.ext hz
      rw [fin3_sum]
      simp [A, escapeCloud, escapeAxis, hival]
  · intro i j hij
    rw [rawMoment, A.integral_start]
    by_cases hi : i = i₀
    · subst i
      have hj : j.val ≠ 0 := by
        intro hz
        apply hij
        exact Fin.ext hz.symm
      rw [fin3_sum]
      simp [A, escapeCloud, escapeAxis, hj]
    · have hival : i.val ≠ 0 := by
        intro hz
        apply hi
        exact Fin.ext hz
      rw [fin3_sum]
      simp [A, escapeCloud, escapeAxis, hival]
  · rw [← A.start_second.total.value]
    rw [A.integral_start]
    rw [fin3_sum]
    simp [A, escapeCloud, escapeAxis_r2 d (by omega)]
    rw [show r2 (0 : Space d) = 0 by simp [r2], hneg]
    nlinarith [hcov]

theorem escapeCloud_diagonal (d : ℕ) (hd : 2 ≤ d) (n : ℕ) (i : Fin d) :
    diagonal (escapeCloud d hd n).start i = if i.val = 0 then (d:ℝ) else 0 := by
  let A := escapeCloud d hd n
  rw [A.diagonal_start, fin3_sum]
  by_cases hi : i.val = 0
  · simp [A, escapeCloud, escapeAxis, hi]
    nlinarith [escape_eta_amplitude d hd n]
  · simp [A, escapeCloud, escapeAxis, hi]

theorem escapeCloud_prescribed_eq (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    prescribed (escapeCloud d hd n).start = prescribed (escapeCloud d hd 0).start := by
  funext t
  funext i
  simp only [prescribed, thermalFactor]
  unfold diffusivity
  rw [escapeCloud_diagonal d hd n i, escapeCloud_diagonal d hd 0 i]

def escapeOrigin (d : ℕ) (hd : 2 ≤ d) (inst : NeZero d) (n : ℕ) : Curve d :=
  @tagLaw d inst (escapeCloud d hd n).start 0 1

def escapeBranch (d : ℕ) (hd : 2 ≤ d) (inst : NeZero d) (n : ℕ) (i : Fin 3) : Curve d :=
  @tagLaw d inst (escapeCloud d hd n).start ((escapeCloud d hd n).z i) 1

def escapeMixture (d : ℕ) (hd : 2 ≤ d) (inst : NeZero d) (n : ℕ) : Curve d :=
  (escapeCloud d hd n).mixture (escapeBranch d hd inst n)

theorem escape_branches (d : ℕ) (hd : 2 ≤ d) (inst : NeZero d) (n : ℕ) :
    (escapeCloud d hd n).Branches (escapeBranch d hd inst n) := by
  exact @Atom.Cloud.tagged_branches d 1 (Fin 3) inferInstance inst
    (escapeCloud d hd n) (escapeCloud_standard d hd n) hd zero_lt_one

theorem escape_flow (d : ℕ) (hd : 2 ≤ d) (inst : NeZero d) (n : ℕ) :
    MomentFlow (escapeMixture d hd inst n) ∧ (escapeMixture d hd inst n) 0 =
      (escapeCloud d hd n).start := by
  exact (escape_branches d hd inst n).mixture_flow (escapeCloud_standard d hd n) hd

theorem escape_origin_linearLaw (d : ℕ) (hd : 2 ≤ d) (inst : NeZero d) (n : ℕ) :
    LinearLaw (prescribed (escapeCloud d hd n).start) (escapeOrigin d hd inst n) := by
  let i₀ : Fin 3 := ⟨0, by omega⟩
  have hbranch := (escape_branches d hd inst n) i₀ |>.1
  have hz : (escapeCloud d hd n).z i₀ = 0 := by simp [i₀, escapeCloud]
  simpa [escapeOrigin, escapeBranch, tagLaw, i₀, escapeCloud, hz] using hbranch

theorem escape_origin_eq (d : ℕ) (hd : 2 ≤ d) (inst : NeZero d) (n : ℕ) :
    escapeOrigin d hd inst n = escapeOrigin d hd inst 0 := by
  have hsys : Atom.physical (escapeCloud d hd n).start =
      Atom.physical (escapeCloud d hd 0).start := by
    unfold Atom.physical
    congr 1
    exact escapeCloud_prescribed_eq d hd n
  change (Atom.physical (escapeCloud d hd n).start).curve (Measure.dirac 0) 1 =
    (Atom.physical (escapeCloud d hd 0).start).curve (Measure.dirac 0) 1
  rw [hsys]

theorem escape_origin_trace (d : ℕ) (hd : 2 ≤ d) (inst : NeZero d) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, r2 x ∂escapeOrigin d hd inst n t) = (d:ℝ) * escapeS t := by
  let A := escapeCloud d hd n
  let ν := escapeOrigin d hd inst n
  let M : ℝ → Fin d → ℝ := prescribed A.start
  have hA : Standard A.start := escapeCloud_standard d hd n
  have hlin : LinearLaw M ν := by
    simpa [M, ν, A] using escape_origin_linearLaw d hd inst n
  have hM : ∀ i u, 0 ≤ u → |M u i| ≤ 2 := by
    intro i u hu
    exact LinearMoments.prescribed_abs_le_two (ν := fun _ => A.start) hA hd i hu
  have hMc : ∀ i, Continuous (fun u => M u i) := by
    intro i
    exact prescribed_cont A.start i
  let E : ℝ → ℝ := fun u => pairing (ν u) (r2 (d := d))
  have hcont : ContinuousOn E (Ici (0:ℝ)) :=
    LinearMoments.moment_continuous HighMoments.r2_polynomialMoment hlin hd hM
  have hRcont : ContinuousOn (LinearMoments.rhs (ν := ν) (M := M)
      (r2 (d := d))) (Ioi (0:ℝ)) :=
    LinearMoments.rhs_r2_continuous hlin hd hM hMc
  have hode : ∀ u, 0 < u → HasDerivAt E (2*((d:ℝ)-E u)) u := by
    intro u hu
    have hder := LinearMoments.moment_deriv HighMoments.r2_polynomialMoment
      hlin hd hM hRcont hu
    have htrace : (∑ i, M u i) = (d:ℝ) := (hA.prescribed_allowed hd hu.le).trace
    have hdiag : E u = ∑ i, diagonal (ν u) i := (hlin.second u hu.le).total.value
    rw [LinearMoments.rhs_r2 hlin hd hu.le, htrace, ← hdiag] at hder
    convert hder using 1
    ring
  have hsol := HighMoments.scalar_linear_ode_solution (A := (d:ℝ)) (rate := 2)
    hcont hode ht
  have hE0 : E 0 = 0 := by
    change pairing (ν 0) (r2 (d := d)) = 0
    rw [show ν 0 = Measure.dirac (0 : Space d) by
      dsimp [ν, escapeOrigin, tagLaw]
      exact Walk.System.curve_zero _ _]
    simp [pairing, r2]
  rw [hE0] at hsol
  change E t = (d:ℝ) * escapeS t
  rw [hsol]
  unfold escapeS
  ring

theorem escape_origin_diagonal (d : ℕ) (hd : 2 ≤ d) (inst : NeZero d) (n : ℕ)
    (i : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    diagonal (escapeOrigin d hd inst n t) i =
      if i.val = 0 then escapeS t - escapeEll d t
      else escapeS t + escapeEll d t / order d := by
  let A := escapeCloud d hd n
  let ν := escapeOrigin d hd inst n
  let M : ℝ → Fin d → ℝ := prescribed A.start
  let q : ℝ := order d
  let b : ℝ := if i.val = 0 then -q else 1
  let γ : ℝ := 4 + 2/q
  let κ : ℝ := escapeKappa d
  let P : ℝ → ℝ := fun u => rawMoment (ν u) i i
  let Q : ℝ → ℝ := fun u => escapeS u + b *
    (Real.exp (-γ*u) - Real.exp (-κ*u))
  have hA : Standard A.start := escapeCloud_standard d hd n
  have hlin : LinearLaw M ν := by
    simpa [M, ν, A] using escape_origin_linearLaw d hd inst n
  have hq : 0 < q := by dsimp [q]; exact order_pos hd
  have hdq : (d:ℝ) = q + 1 := by dsimp [q, order]; ring
  have hM : ∀ j u, 0 ≤ u → |M u j| ≤ 2 := by
    intro j u hu
    exact LinearMoments.prescribed_abs_le_two (ν := fun _ => A.start) hA hd j hu
  have hMc : ∀ j, Continuous (fun u => M u j) := by
    intro j
    exact prescribed_cont A.start j
  have hD : diffusivity A.start i = (if i.val = 0 then 0 else (d:ℝ)/q) := by
    unfold diffusivity
    rw [escapeCloud_diagonal d hd n i]
    by_cases hi : i.val = 0
    · simp [hi, order]
    · simp [hi, q]
  have hDsub : diffusivity A.start i - 1 = b/q := by
    by_cases hi : i.val = 0
    · simp [hD, b, hi]
      field_simp [hq.ne']
    · simp [hD, b, hi]
      rw [hdq]
      field_simp [hq.ne']
      ring
  have hMform (u : ℝ) : M u i = 1 + Real.exp (-κ*u) * (b/q) := by
    dsimp [M, prescribed, thermalFactor, κ]
    rw [hDsub]
    rfl
  have htrace (u : ℝ) (hu : 0 ≤ u) :
      (∑ j, diagonal (ν u) j) = (d:ℝ) * escapeS u := by
    calc
      ∑ j, diagonal (ν u) j = ∫ x, r2 x ∂ν u :=
        (hlin.second u hu).total.value.symm
      _ = (d:ℝ) * escapeS u := escape_origin_trace d hd inst n hu
  have hPcont : ContinuousOn P (Ici (0:ℝ)) := by
    have h := LinearMoments.moment_continuous (Conservation.pairMoment_spec i i)
      hlin hd hM
    simpa [P, rawMoment, Conservation.pairMoment, pairing] using h
  have hRcont : ContinuousOn (LinearMoments.rhs (ν := ν) (M := M)
      (Conservation.pairMoment i i)) (Ioi (0:ℝ)) :=
    LinearMoments.rhs_pairMoment_continuous hlin hd hM hMc i i
  have hPder (u : ℝ) (hu : 0 < u) : HasDerivAt P
      (2*(1 + Real.exp (-κ*u)*(b/q)) + (2/q)*((d:ℝ)*escapeS u-P u)-4*P u) u := by
    have hder := LinearMoments.moment_deriv (Conservation.pairMoment_spec i i)
      hlin hd hM hRcont hu
    rw [LinearMoments.rhs_pairMoment hlin hd hu.le i i] at hder
    simp only [ite_true] at hder
    rw [htrace u hu.le, hMform u] at hder
    simpa [P, rawMoment, Conservation.pairMoment, pairing, q] using hder
  have hqκ : κ = γ + 2/q := by
    dsimp [κ, γ, q, escapeKappa]
    have hdq' : (d:ℝ) = order d + 1 := by unfold order; ring
    rw [hdq']
    field_simp [order_pos hd |>.ne']
    ring
  have hγd : γ - 2*(d:ℝ)/q = 2 := by
    dsimp [γ, q]
    have hdq' : (d:ℝ) = order d + 1 := by unfold order; ring
    rw [hdq']
    field_simp [order_pos hd |>.ne']
    ring
  have hQcont : ContinuousOn Q (Ici (0:ℝ)) := by
    dsimp [Q, escapeS, γ, κ]
    fun_prop
  have hQder (u : ℝ) : HasDerivAt Q
      (2*Real.exp (-2*u) + b*(-γ*Real.exp (-γ*u)+κ*Real.exp (-κ*u))) u := by
    have he₂ : HasDerivAt (fun z : ℝ => Real.exp (-2*z))
        (-2*Real.exp (-2*u)) u := by
      convert (((hasDerivAt_id' u).const_mul (-2)).exp) using 1; ring
    have heγ : HasDerivAt (fun z : ℝ => Real.exp (-γ*z))
        (-γ*Real.exp (-γ*u)) u := by
      convert (((hasDerivAt_id' u).const_mul (-γ)).exp) using 1; ring
    have heκ : HasDerivAt (fun z : ℝ => Real.exp (-κ*z))
        (-κ*Real.exp (-κ*u)) u := by
      convert (((hasDerivAt_id' u).const_mul (-κ)).exp) using 1; ring
    have hs : HasDerivAt escapeS (2*Real.exp (-2*u)) u := by
      unfold escapeS
      convert (hasDerivAt_const u (1:ℝ)).sub he₂ using 1; ring
    have hsum := hs.add ((heγ.sub heκ).const_mul b)
    convert hsum using 1; ring
  have hQrhs (u : ℝ) :
      2*Real.exp (-2*u) + b*(-γ*Real.exp (-γ*u)+κ*Real.exp (-κ*u)) =
        2*(1 + Real.exp (-κ*u)*(b/q)) +
          (2/q)*((d:ℝ)*escapeS u-Q u)-4*Q u := by
    let E₂ := Real.exp (-2*u)
    let Eγ := Real.exp (-γ*u)
    let Eκ := Real.exp (-κ*u)
    have hexpand :
        2*(1 + Eκ*(b/q)) + (2/q)*((d:ℝ)*escapeS u-Q u)-4*Q u =
          (γ-2*(d:ℝ)/q)*E₂ - γ*b*Eγ + (γ+2/q)*b*Eκ := by
      dsimp [Q, escapeS, γ, q, E₂, Eγ, Eκ]
      have hdq' : (d:ℝ) = order d + 1 := by unfold order; ring
      rw [hdq']
      field_simp [order_pos hd |>.ne']
      ring
    calc
      _ = 2*E₂ - γ*b*Eγ + κ*b*Eκ := by dsimp [E₂, Eγ, Eκ]; ring
      _ = (γ-2*(d:ℝ)/q)*E₂ - γ*b*Eγ + (γ+2/q)*b*Eκ := by
        rw [hγd, hqκ]
      _ = 2*(1 + Eκ*(b/q)) + (2/q)*((d:ℝ)*escapeS u-Q u)-4*Q u := hexpand.symm
  let F : ℝ → ℝ := fun u => P u - Q u
  have hFcont : ContinuousOn F (Ici (0:ℝ)) := hPcont.sub hQcont
  have hFder (u : ℝ) (hu : 0 < u) : HasDerivAt F (γ*(0-F u)) u := by
    have hp := hPder u hu
    have hq' := hQder u
    have he := hp.sub hq'
    apply HasDerivAt.congr_deriv he
    rw [hQrhs]
    dsimp [F]
    ring
  have hP0 : P 0 = 0 := by
    dsimp [P, ν, escapeOrigin, tagLaw]
    rw [Walk.System.curve_zero]
    simp [rawMoment]
  have hQ0 : Q 0 = 0 := by
    simp [Q, escapeS]
  have hF0 : F 0 = 0 := by simp [F, hP0, hQ0]
  have hsol := HighMoments.scalar_linear_ode_solution (A := 0) (rate := γ)
    hFcont hFder ht
  have hEq : P t = Q t := by
    have hFt : F t = 0 := by simpa [hF0] using hsol
    exact sub_eq_zero.mp (by simpa [F] using hFt)
  have hγeq : γ = 2 + escapeNu d := by
    dsimp [γ, q, escapeNu]
    change 4 + 2/order d = 2 + 2*(d:ℝ)/order d
    have hdq' : (d:ℝ) = order d + 1 := by unfold order; ring
    rw [hdq']
    field_simp [order_pos hd |>.ne']
    ring
  change P t = if i.val = 0 then escapeS t - escapeEll d t
    else escapeS t + escapeEll d t / order d
  by_cases hi : i.val = 0
  · have hiEq : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hiEq] at *
    rw [hEq]
    change escapeS t + b*(Real.exp (-γ*t)-Real.exp (-κ*t)) = escapeS t - escapeEll d t
    have hb : b = -q := by
      dsimp [b]
      exact ite_eq_left hi
    rw [hb, hγeq, show κ = escapeKappa d by rfl,
      show q = order d by rfl]
    unfold escapeEll
    unfold escapeR
    ring
  · rw [hEq]
    rw [ite_eq_right hi]
    change escapeS t + b*(Real.exp (-γ*t)-Real.exp (-κ*t)) = escapeS t + escapeEll d t / order d
    rw [show b = 1 by dsimp [b]; rw [ite_eq_right hi], hγeq,
      show κ = escapeKappa d by rfl]
    unfold escapeEll
    unfold escapeR
    field_simp [order_pos hd |>.ne']

end
end Landau.Velocity
