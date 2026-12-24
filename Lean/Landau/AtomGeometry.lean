module

public import Landau.AtomMatrix
public import Landau.NormalizedMeasure
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-! The exceptional scaling occurs exactly for collinear point sets, in
the usual affine sense. Strict positivity of all the weights is used to
deduce pointwise information from vanishing coordinate variances. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 470000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]

namespace Cloud
variable {A : Cloud ι d}

def exponent (A : Cloud ι d) : ℝ := by
  classical
  exact if Collinear ℝ (Set.range A.z) then (d:ℝ)+1 else d

theorem centered_line (hs : Normalized A.start) (hl : Collinear ℝ (Set.range A.z)) :
    ∃ (w : Space d) (c : ι → ℝ), ∀ i, A.z i = c i • w := by
  obtain ⟨a,w,hw⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hl
  choose c hc using fun i => hw (A.z i) ⟨i,rfl⟩
  let m := ∑ i, A.p i*c i
  have he (j : Fin d) : a j = -(m*w j) := by
    have hu := hs.centered j
    rw [firstMoment,A.integral_start] at hu
    simp only [hc,vadd_eq_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,← mul_assoc,
      Finset.sum_add_distrib,← Finset.sum_mul,A.total,one_mul] at hu
    change m * w j + a j = 0 at hu
    linarith only [hu]
  refine ⟨w,fun i => c i - m,fun i => ?_⟩
  ext j
  simp only [hc,vadd_eq_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he]
  ring

theorem line_variance (hs : Standard A.start) (hd : 2 ≤ d)
    (hl : Collinear ℝ (Set.range A.z)) : ∃ i, diffusivity A.start i = 0 := by
  obtain ⟨w,c,hc⟩ := centered_line hs.normalized hl
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trace.trans_ne hd')
  have hz (j : Fin d) (hj : j ≠ i) : diagonal A.start j = 0 := by
    have he : w j * diagonal A.start i = w i * rawMoment A.start i j := by
      rw [A.diagonal_start,rawMoment,A.integral_start,Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hc,Pi.smul_apply,smul_eq_mul]
      ring
    rw [hs.diagonalized i j hj.symm,mul_zero] at he
    have hw := (mul_eq_zero.mp he).resolve_right hi
    simp [A.diagonal_start,hc,hw]
  have hu := hs.trace
  rw [Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp)] at hu
  exact ⟨i,by rw [diffusivity,hu,sub_self,zero_div]⟩

theorem singular_iff (hs : Standard A.start) (hd : 2 ≤ d) :
    (∃ i, diffusivity A.start i = 0) ↔ Collinear ℝ (Set.range A.z) := by
  refine ⟨?_,line_variance hs hd⟩
  rintro ⟨j,hj⟩
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨0,e j,?_⟩
  rintro _ ⟨k,rfl⟩
  refine ⟨A.z k j,?_⟩
  ext i
  by_cases hij : i = j
  · subst i
    simp [vadd_eq_add,e]
  simp only [vadd_eq_add,add_zero,Pi.smul_apply,smul_eq_mul]
  rw [A.coord_vanish i (axis_variance hs hd hij hj).1 k]
  simp [e,Ne.symm hij]

theorem dimension_eq (hs : Standard A.start) (hd : 2 ≤ d) :
    dimension A.start = A.exponent := by
  classical
  simp only [dimension,exponent,singular_iff hs hd]

def moved (A : Cloud ι d) (P : Similarity d) : Cloud ι d where
  z := P.act ∘ A.z
  p := A.p
  distinct := P.embedding.injective.comp A.distinct
  positive := A.positive
  total := A.total

theorem start_moved (A : Cloud ι d) (P : Similarity d) :
    (A.moved P).start = P.image 1 A.start := by
  rw [Similarity.image,ENNReal.ofReal_one,one_smul,start,start,A.map_combination _ P.measurable]
  simp only [Measure.map_dirac]
  rfl

theorem collinear_moved (A : Cloud ι d) (P : Similarity d) (hl : Collinear ℝ (Set.range A.z)) :
    Collinear ℝ (Set.range (A.moved P).z) := by
  obtain ⟨a,w,hw⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hl
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨P.act a,P.L w,?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨r,hr⟩ := hw (A.z i) ⟨i,rfl⟩
  refine ⟨r,?_⟩
  change P.act (A.z i) = _
  simp only [hr,vadd_eq_add,Similarity.act,map_add,map_smul,add_assoc]

theorem exponent_moved (A : Cloud ι d) (P : Similarity d) :
    (A.moved P).exponent = A.exponent := by
  classical
  have he : Collinear ℝ (Set.range (A.moved P).z) ↔ Collinear ℝ (Set.range A.z) := by
    refine ⟨fun h => ?_,A.collinear_moved P⟩
    have hh := (A.moved P).collinear_moved P.symm h
    have hz : ((A.moved P).moved P.symm).z = A.z := funext fun i => P.symm_act _
    rwa [hz] at hh
  simp only [exponent,he]

end Cloud

end
end Landau.Velocity.Atom
