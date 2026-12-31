module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.API
public import OAI.NumberTheory.Langlands.EquivExact

/-! Intrinsic comparison: coherent tensor category with rank, degree
and action determines lengths and effective divisor profiles. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {B' : Base} [B'.R.NeutralTensor] {T' : Tower B'} {M : T'.Level}

structure Match (F : TFun L.H.C M.H.C) (z : L.Z ≃ₜ* M.Z) : Prop where
  equiv : F.toAF.IsEquiv
  rank (X) : M.H.rk (F X) = L.H.rk X
  degree (X) : M.H.deg (F X) = L.H.deg X
  time (u) : (z u).1 = u.1
  action (u X) :
    Nonempty (IsoA (F ((L.D.translate false u).c X))
      ((M.D.translate false (z u)).c (F X)))

structure Agreement (D : Venue L) (E : Venue M)
    (F : TFun L.H.C M.H.C) (φ : M.Pt ≃ₜ L.Pt) : Prop where
  point (x X) : φ x X = x (F X)
  eta : MeasurePreserving φ (eta M) (eta L)
  trace (x X s) : E.trace x (F X) s = D.trace (φ x) X s
  takes : Gauge.Takes F.toAF
  profile {f P g} : D.Represents f P → Gauge.TakenSeq F.toAF f g →
    E.Represents g (P ∘ φ)

structure FullAgreement (D : Venue L) (E : Venue M)
    (F : TFun L.H.C M.H.C) (φ : M.Pt ≃ₜ L.Pt) : Prop extends Agreement D E F φ where
  extension : ∃ i : Map L.H M.H, i.cT = F
  trial (i : Map L.H M.H) (hi : i.cT = F)
      {C : Ac} {V : C → Type} {I : Type} {X : C}
      (x d) (G : AF C L.H.B) (t : PPTrial V I X)
      (y : ∀ {Y}, V Y → Sb (L.H.gen (G Y))) (age : I → ℝ) :
    E.trialLen x d (G.seq i.bundleAF) t (fun j => i.g.sub (y j)) age =
      D.trialLen (φ x) d G t y age
  wire (i : Map L.H M.H) (hi : i.cT = F)
      {V : B.R.N → Type} {I : Type} {X : B.R.N}
      (x d) (t : PPTrial V I X)
      (y : ∀ {Y}, V Y → L.D.sub.sys.pred Y) (age : I → ℝ) :
    E.trialLen x d ((L.horiz false).F.toAF.seq i.bundleAF) t
        (fun j => i.g.sub ((L.horiz false).cut (y j))) age =
      D.wireTrialLen (φ x) d t y age

class HaveAxisIntrinsic : Prop where
  compare
    {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
      [SecondCountableTopology T.K] {L : T.Level}
    {B' : Base} [B'.R.NeutralTensor] [B'.Valid] {T' : Tower B'} [T'.Valid]
      [SecondCountableTopology T'.K] {M : T'.Level}
    (D : Venue L) (E : Venue M) (d : D.Laws) (e : E.Laws)
    {F : TFun L.H.C M.H.C} {z : L.Z ≃ₜ* M.Z} :
      Match F z → ∃ φ, FullAgreement D E F φ

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
