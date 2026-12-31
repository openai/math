module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit

/-! Places, lengths and ideals in any realization. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}


namespace Venue

structure Site (D : Venue L) {S : Arith} (i : Map L.H S) : Prop extends D.Ideals i where
  inverse (I : S.Ideal) : ∃ K, I.form + K = 0
  visits {V} : Cell V → ∃ v r, D.Visit i V v r
  trial {V v r} (h : D.Visit i V v r)
      {C : Ac} {U : C → Type} {I : Type} {X : C}
      (e d) (G : AF C L.H.B) (t : PPTrial U I X)
      (y : ∀ {Y}, U Y → Sb (L.H.gen (G Y))) (age : I → ℝ) :
    D.trialLen (r e) d G t y age =
      e.trialLen v.canSpec d (G.seq i.bundleAF) t (fun j => i.g.sub (y j)) age
  wire {V v r} (h : D.Visit i V v r)
      {U : B.R.N → Type} {I : Type} {X : B.R.N}
      (e d) (t : PPTrial U I X)
      (y : ∀ {Y}, U Y → L.D.sub.sys.pred Y) (age : I → ℝ) :
    D.wireTrialLen (r e) d t y age =
      e.trialLen v.canSpec d ((L.horiz false).F.toAF.seq i.bundleAF) t
        (fun j => i.g.sub ((L.horiz false).cut (y j))) age

end Venue

class HaveSites : Prop where
  site {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
      [SecondCountableTopology T.K] {L : T.Level} {D : Venue L}
      (d : D.Laws) {S : Arith} (h : S.DescentScope) (i : Map L.H S) : D.Site i
  base (B : Base) [B.Valid] : B.R.DescentScope
  strong {R S : Arith} : R.DescentScope → (∃ Λ, S.EC Λ) →
    ∀ m : Map R S, m.Strong → S.DescentScope

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
