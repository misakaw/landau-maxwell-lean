module

public import Landau.SampleModel

@[expose] public section

/-! Continuous functions of finitely many real observations.  This
description works for the uncountable family of times and models. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {I E G : Type} [TopologicalSpace E] [TopologicalSpace G]

structure Cylinder (f : (I → ℝ) → E) : Prop where
  cont : Continuous f
  finite : ∃ s : Finset I, ∀ x y : I → ℝ, (∀ i ∈ s, x i = y i) → f x = f y

namespace Cylinder

variable {f : (I → ℝ) → E} {g : (I → ℝ) → G}

theorem coord (i : I) : Cylinder (fun x => x i) :=
  ⟨continuous_apply _,{i},fun x y h => h i (by simp)⟩

theorem const (a : E) : Cylinder (fun _ : I → ℝ => a) :=
  ⟨continuous_const,∅,fun _ _ _ => rfl⟩

theorem comp (h : Cylinder f) {T : E → G} (hT : Continuous T) :
    Cylinder (fun r => T (f r)) := by
  obtain ⟨s,hs⟩ := h.finite
  exact ⟨hT.comp h.cont,s,fun x y he => congrArg T (hs x y he)⟩

theorem pair (h : Cylinder f) (k : Cylinder g) : Cylinder (fun r => (f r,g r)) := by
  classical
  obtain ⟨s,hs⟩ := h.finite
  obtain ⟨t,ht⟩ := k.finite
  refine ⟨h.cont.prodMk k.cont,s ∪ t,fun x y he => ?_⟩
  exact Prod.ext (hs x y (fun i hi => he i (Finset.mem_union_left _ hi)))
    (ht x y (fun i hi => he i (Finset.mem_union_right _ hi)))

theorem combine {B : Type} [TopologicalSpace B] (h : Cylinder f) (k : Cylinder g)
    {T : E → G → B} (hT : Continuous (fun p : E × G => T p.1 p.2)) :
    Cylinder (fun r => T (f r) (g r)) := (h.pair k).comp hT

theorem family {J : Type} [Fintype J] {F : (I → ℝ) → J → E}
    (h : ∀ j, Cylinder (fun r => F r j)) : Cylinder F := by
  classical
  choose s hs using fun j => (h j).finite
  refine ⟨continuous_pi fun j => (h j).cont,Finset.univ.biUnion s,fun x y he => ?_⟩
  exact funext fun j => hs j x y (fun i hi =>
    he i (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩))

theorem plus [Add E] [ContinuousAdd E] {b : (I → ℝ) → E} (h : Cylinder f) (k : Cylinder b) :
    Cylinder (fun r => f r + b r) :=
  h.combine k (T := (· + ·)) (continuous_fst.add continuous_snd)

theorem sub [Sub E] [ContinuousSub E] {b : (I → ℝ) → E} (h : Cylinder f) (k : Cylinder b) :
    Cylinder (fun r => f r - b r) :=
  h.combine k (T := (· - ·)) (continuous_fst.sub continuous_snd)

theorem mul [Mul E] [ContinuousMul E] {b : (I → ℝ) → E} (h : Cylinder f) (k : Cylinder b) :
    Cylinder (fun r => f r * b r) :=
  h.combine k (T := (· * ·)) (continuous_fst.mul continuous_snd)

theorem smul [SMul E G] [ContinuousSMul E G] (h : Cylinder f) (k : Cylinder g) :
    Cylinder (fun r => f r • g r) :=
  h.combine k (T := (· • ·)) (continuous_fst.smul continuous_snd)

theorem sum [AddCommMonoid E] [ContinuousAdd E] {J : Type} (s : Finset J)
    {F : J → (I → ℝ) → E} (h : ∀ j ∈ s, Cylinder (F j)) :
    Cylinder (fun r => ∑ j ∈ s, F j r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).plus
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem factor (h : Cylinder f) :
    ∃ (s : Finset I) (F : (s → ℝ) → E), Continuous F ∧ f = F ∘ s.restrict := by
  classical
  obtain ⟨s,hs⟩ := h.finite
  let extend := fun y : s → ℝ => fun i => if hi : i ∈ s then y ⟨i,hi⟩ else 0
  have he : Continuous extend := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ s
    · simp only [extend,hi,dite_eq_left]
      exact continuous_apply _
    · simp only [extend,hi]
      exact continuous_const
  refine ⟨s,f ∘ extend,h.cont.comp he,funext fun x => hs x _ ?_⟩
  intro i hi
  simp [extend,hi,Finset.restrict]

theorem measurable [MeasurableSpace E] [BorelSpace E]
    (h : Cylinder f) : Measurable f := by
  obtain ⟨s,F,hF,rfl⟩ := h.factor
  exact hF.measurable.comp (Finset.measurable_restrict s)

end Cylinder

theorem Model.cylinder (M : Model d) (t : ℝ) : Cylinder (M.value t) :=
  Cylinder.family fun i => Cylinder.coord (M,t,i)

theorem driver_cylinder [NeZero d] (a : Channel d) (t : ℝ) :
    Cylinder (driver a t) := Cylinder.coord (meter a,t,0)

end
end Landau.Velocity.Walk
