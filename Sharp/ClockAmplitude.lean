module
public import Sharp.ClockJet
public import Sharp.ClockRoot
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace ClockJet

def total (s : Fin d → ClockJet) : ClockJet where
  v := fun a b x => ∑ i, (s i).v a b x
  l := fun a b x => ∑ i, (s i).l a b x
  r := fun a b x => ∑ i, (s i).r a b x
  m := fun a b x => ∑ i, (s i).m a b x
  cv := continuousOn_finsetSum _ fun i _ => (s i).cv
  cl := continuousOn_finsetSum _ fun i _ => (s i).cl
  cr := continuousOn_finsetSum _ fun i _ => (s i).cr
  cm := continuousOn_finsetSum _ fun i _ => (s i).cm
  dl := fun x h a b ha hb => HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (s i).dl x h a b ha hb
  dr := fun x h a b ha hb => HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (s i).dr x h a b ha hb
  dm := fun x h a b ha hb => HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (s i).dm x h a b ha hb

end ClockJet

structure ClockAmp where
  v : ℝ → ℝ → ℝ
  p : ℝ → ℝ → ℝ
  cv : ContinuousOn (fun z : ℝ × ℝ => v z.1 z.2) clockStrip
  cp : ContinuousOn (fun z : ℝ × ℝ => p z.1 z.2) clockStrip
  dp : ∀ a x, 0 < a → x ∈ Icc (0:ℝ) 1 → HasDerivAt (fun u => v u x) (p a x) a

namespace ClockAmp

def root (hd : 2 ≤ d) (hs : Standard μ) (i : Fin d) : ClockAmp where
  v := clockRoot μ i
  p := clockRootD μ i
  cv := (((prescribed_cont μ i).comp (continuous_fst.mul continuous_snd)).sqrt).continuousOn
  cp := clockRootD_cont hd hs i
  dp := fun _ _ ha hx => clockRoot_deriv hd hs i ha hx.1

def idAmp : ClockAmp where
  v := fun u _ => u
  p := fun _ _ => 1
  cv := continuous_fst.continuousOn
  cp := continuousOn_const
  dp := fun a _ _ _ => hasDerivAt_id' a

def scale : ClockAmp where
  v := fun u _ => Real.sqrt u
  p := fun u _ => 1/(2*Real.sqrt u)
  cv := continuous_fst.sqrt.continuousOn
  cp := by
    refine ContinuousOn.div continuousOn_const (continuousOn_const.mul
      continuous_fst.sqrt.continuousOn) ?_
    intro z hz
    exact mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hz.1).ne'
  dp := fun _ _ ha _ => Real.hasDerivAt_sqrt ha.ne'

variable (z : ClockAmp)

def left : ClockJet where
  v := fun a _ => z.v a
  l := fun a _ => z.p a
  r := fun _ _ _ => 0
  m := fun _ _ _ => 0
  cv := z.cv.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
    fun _ hw => ⟨hw.1,hw.2.2⟩
  cl := z.cp.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
    fun _ hw => ⟨hw.1,hw.2.2⟩
  cr := continuousOn_const
  cm := continuousOn_const
  dl := fun x h a _ ha _ => z.dp a x ha h
  dr := fun _ _ _ _ _ _ => hasDerivAt_const _ _
  dm := fun _ _ _ _ _ _ => hasDerivAt_const _ _

def right : ClockJet where
  v := fun _ b => z.v b
  l := fun _ _ _ => 0
  r := fun _ b => z.p b
  m := fun _ _ _ => 0
  cv := z.cv.comp continuous_snd.continuousOn fun _ hw => hw.2
  cl := continuousOn_const
  cr := z.cp.comp continuous_snd.continuousOn fun _ hw => hw.2
  cm := continuousOn_const
  dl := fun _ _ _ _ _ _ => hasDerivAt_const _ _
  dr := fun x h _ b _ hb => z.dp b x hb h
  dm := fun _ _ _ _ _ _ => hasDerivAt_const _ _

def pair : ClockJet := z.left.mul z.right

def gap : ClockJet := (z.left.sub z.right).mul (z.left.sub z.right)

theorem gap_v (a b x : ℝ) : z.gap.v a b x = (z.v a x - z.v b x)^2 :=
  (sq _).symm

theorem gap_diag (t x : ℝ) :
    z.gap.v t t x = 0 ∧ z.gap.l t t x = 0 ∧ z.gap.r t t x = 0 ∧
      z.gap.m t t x = -2*(z.p t x)^2 := by
  simp only [gap,ClockJet.mul,ClockJet.sub,left,right,sub_self,mul_zero,zero_mul,
    sub_zero,zero_sub,add_zero,true_and]
  ring

end ClockAmp

#print axioms ClockAmp.gap_diag
#print axioms ClockAmp.root

end
end Landau.Sharp
