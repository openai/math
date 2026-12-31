module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Libretto.Screen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Fest
public import OAI.NumberTheory.Langlands.FundamentalCurve.SightProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FramePositive

/-!
# Bare criterion yields Show
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
open Pairing ED Forms
variable [Division] [Algebra K0 B.k] [L.BenchKit] [L.Running]
open scoped BenchKit
variable {X Y : L.Spool} {d : Type} [Fintype d]
variable [Points B.k] [Points.FramesAPI B.k]
variable {H : Harmonic L.ground.K} {m : Metering (L.groundKit H)}

variable [Division.Laws] [PencilExtension.{0}] [L.Outlook] [B.R.Coherent]

omit [L.BenchKit] [L.Running] [Points B.k] [Points.FramesAPI B.k]
    [SecondCountableTopology T.K] [Algebra K0 B.k] in
lemma rowPad {A : Diagram d L.H.B} (ha : L.hScalar.Horizontal A)
    {Z : L.H.B} (hz : brank Z = 1) (x v) :
    L.rowDefect (A.post (tRight Z)) x v = L.rowDefect A x v := by
  have pos : 0 < brank Z := by rw [hz]; exact zero_lt_one
  simp only [rowDefect, Outlook.gram_spect ha pos,
    L.spect_real (Outlook.ambient_valid (L := L)) ha pos]

variable [Points.HeightAPI B.k] [T.FeeLift] [B.R.Spot] [L.WindowDepth] [L.Barrack]

public theorem fest_show {j : H →ₗᵢ[ℂ] L.height} (h : Facing m j)
    (b : L.transverse.Tariff)
    {S F U p q f t δ} (g : Fest j S F U p q f t δ) :
    Show m S F U (p - q) (-p - q) f t δ := by
  obtain ⟨d,e,ι,fd,fe,fi,u,v,x,y,s,D,c,G,hr,hg,rg,k,n⟩ := g
  obtain ⟨Z,P,z,a⟩ := Libretto.play b hr
  obtain ⟨X,r⟩ := Barrack.spool (L := L) 1 zero_le_one
  obtain ⟨Y,R,ry,_⟩ := Barrack.mount hg X (r.trans rg.symm) (fun i : Empty => i.elim)
  refine ⟨d,e,ι,fd,fe,fi,u,v,x,y,P.spool,(s.pad Z).scene P,D,c,_,R,a,?_,?_,
    _,_,liveSight P h,stillSight R h,?_⟩
  · refine (brank_tensor ..).trans ?_
    change brank (G 0) * Y.h.rank = 1
    rw [rg,ry,one_mul]
  · intro W w
    exact Libretto.forecast P (((k.left z).right ry).right w)
  · have rz : brank ((L.horiz false).F Z) = 1 := z
    have ry' : brank Y.h.inB = 1 := ry
    simpa only [Libretto.pad,rowPad hr.slot rz,rowPad hg ry'] using n

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
