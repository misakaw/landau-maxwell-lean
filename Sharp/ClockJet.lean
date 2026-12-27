module
public import Sharp.ClockRectIntegral
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


/-- A scalar kernel with two parameter derivatives and one mixed derivative.
Only first derivatives of the individual noise amplitudes are needed. -/
structure ClockJet where
  v : ℝ → ℝ → ℝ → ℝ
  l : ℝ → ℝ → ℝ → ℝ
  r : ℝ → ℝ → ℝ → ℝ
  m : ℝ → ℝ → ℝ → ℝ
  cv : clockCont v
  cl : clockCont l
  cr : clockCont r
  cm : clockCont m
  dl : ∀ x ∈ Icc (0:ℝ) 1, ∀ a b, 0 < a → 0 < b →
    HasDerivAt (fun u => v u b x) (l a b x) a
  dr : ∀ x ∈ Icc (0:ℝ) 1, ∀ a b, 0 < a → 0 < b →
    HasDerivAt (fun u => v a u x) (r a b x) b
  dm : ∀ x ∈ Icc (0:ℝ) 1, ∀ a b, 0 < a → 0 < b →
    HasDerivAt (fun u => l a u x) (m a b x) b

namespace ClockJet

variable (F G : ClockJet)

theorem rect (ht : 0 < t) :
    Tendsto (fun z : ℝ × ℝ =>
      clockRect (fun a b => ∫ x in (0:ℝ)..1, F.v a b x) t z.1 z.2)
        clockFilter (𝓝 (∫ x in (0:ℝ)..1, F.m t t x)) :=
  clock_rect_integral F.dl F.dm F.cv F.cm ht

def zeroParam (g : ℝ → ℝ) (hc : Continuous g) : ClockJet where
  v := fun _ _ => g
  l := fun _ _ _ => 0
  r := fun _ _ _ => 0
  m := fun _ _ _ => 0
  cv := (hc.comp continuous_snd.snd).continuousOn
  cl := continuousOn_const
  cr := continuousOn_const
  cm := continuousOn_const
  dl := fun _ _ _ _ _ _ => hasDerivAt_const _ _
  dr := fun _ _ _ _ _ _ => hasDerivAt_const _ _
  dm := fun _ _ _ _ _ _ => hasDerivAt_const _ _

def c (a : ℝ) := zeroParam (fun _ => a) continuous_const

def add : ClockJet where
  v := fun a b x => F.v a b x + G.v a b x
  l := fun a b x => F.l a b x + G.l a b x
  r := fun a b x => F.r a b x + G.r a b x
  m := fun a b x => F.m a b x + G.m a b x
  cv := ContinuousOn.add F.cv G.cv
  cl := ContinuousOn.add F.cl G.cl
  cr := ContinuousOn.add F.cr G.cr
  cm := ContinuousOn.add F.cm G.cm
  dl := fun x h a b ha hb => (F.dl x h a b ha hb).add (G.dl x h a b ha hb)
  dr := fun x h a b ha hb => (F.dr x h a b ha hb).add (G.dr x h a b ha hb)
  dm := fun x h a b ha hb => (F.dm x h a b ha hb).add (G.dm x h a b ha hb)

def sub : ClockJet where
  v := fun a b x => F.v a b x - G.v a b x
  l := fun a b x => F.l a b x - G.l a b x
  r := fun a b x => F.r a b x - G.r a b x
  m := fun a b x => F.m a b x - G.m a b x
  cv := ContinuousOn.sub F.cv G.cv
  cl := ContinuousOn.sub F.cl G.cl
  cr := ContinuousOn.sub F.cr G.cr
  cm := ContinuousOn.sub F.cm G.cm
  dl := fun x h a b ha hb => (F.dl x h a b ha hb).sub (G.dl x h a b ha hb)
  dr := fun x h a b ha hb => (F.dr x h a b ha hb).sub (G.dr x h a b ha hb)
  dm := fun x h a b ha hb => (F.dm x h a b ha hb).sub (G.dm x h a b ha hb)

def mul : ClockJet where
  v := fun a b x => F.v a b x * G.v a b x
  l := fun a b x => F.l a b x * G.v a b x + F.v a b x * G.l a b x
  r := fun a b x => F.r a b x * G.v a b x + F.v a b x * G.r a b x
  m := fun a b x => F.m a b x * G.v a b x + F.l a b x * G.r a b x +
    (F.r a b x * G.l a b x + F.v a b x * G.m a b x)
  cv := ContinuousOn.mul F.cv G.cv
  cl := (ContinuousOn.mul F.cl G.cv).add (ContinuousOn.mul F.cv G.cl)
  cr := (ContinuousOn.mul F.cr G.cv).add (ContinuousOn.mul F.cv G.cr)
  cm := ((ContinuousOn.mul F.cm G.cv).add (ContinuousOn.mul F.cl G.cr)).add
    ((ContinuousOn.mul F.cr G.cl).add (ContinuousOn.mul F.cv G.cm))
  dl := fun x h a b ha hb => (F.dl x h a b ha hb).fun_mul (G.dl x h a b ha hb)
  dr := fun x h a b ha hb => (F.dr x h a b ha hb).fun_mul (G.dr x h a b ha hb)
  dm := fun x h a b ha hb => ((F.dm x h a b ha hb).fun_mul (G.dr x h a b ha hb)).add
    ((F.dr x h a b ha hb).fun_mul (G.dm x h a b ha hb))

def exp : ClockJet where
  v := fun a b x => Real.exp (F.v a b x)
  l := fun a b x => Real.exp (F.v a b x) * F.l a b x
  r := fun a b x => Real.exp (F.v a b x) * F.r a b x
  m := fun a b x => Real.exp (F.v a b x) * F.r a b x * F.l a b x +
    Real.exp (F.v a b x) * F.m a b x
  cv := ContinuousOn.rexp F.cv
  cl := (ContinuousOn.rexp F.cv).mul F.cl
  cr := (ContinuousOn.rexp F.cv).mul F.cr
  cm := (((ContinuousOn.rexp F.cv).mul F.cr).mul F.cl).add
    ((ContinuousOn.rexp F.cv).mul F.cm)
  dl := fun x h a b ha hb => (F.dl x h a b ha hb).exp
  dr := fun x h a b ha hb => (F.dr x h a b ha hb).exp
  dm := fun x h a b ha hb => (F.dr x h a b ha hb).exp.fun_mul (F.dm x h a b ha hb)

end ClockJet

#print axioms ClockJet.rect
#print axioms ClockJet.mul
#print axioms ClockJet.exp

end
end Landau.Sharp
