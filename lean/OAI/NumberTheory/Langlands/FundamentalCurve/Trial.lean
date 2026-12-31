module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsCompactAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Red
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Window tests

fc:orb:windows for PP tests including markers; also unmarked long-window
law. Given both for tests based on the fixed wire category, with cuts in
the horizontal system (`wireTrialLen`), and based on any additive functor
to horizontal bundles, with generic cuts there (`trialLen`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Filter

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

section Bundle

variable {C : Ac} {V : C → Type} {I : Type} {X : C}

/-- Window test based on horizontal bundles. -/
def CompactPt.trialLen (x : L.CompactPt) (d : ℝ)
    (F : AF C L.H.B) (t : PPTrial V I X)
    (y : ∀ {Y}, V Y → Sb (L.H.gen (F Y))) (age : I → ℝ) : ℝ :=
  x.eval.trialLen (B.compact _).canSpec d (F.seq (L.horiz false).realize.bundleAF) t
    (fun i => (L.horiz false).realize.g.sub (y i)) age

/-- Generic answer to unmarked test. -/
def genericTrialLen (L : T.Level)
    (F : AF C L.H.B) (t : PPTrial V Empty X) (y : ∀ {Y}, V Y → Sb (L.H.gen (F Y))) : ℝ :=
  let a : Sb (L.H.gen (F X)) := t.read (S := (F.seq L.H.gen).pp.toRawPP) y Empty.elim
  L.H.rank a.obj

end Bundle

class TrialLaws (L : T.Level) [L.CompactLaws] : Prop where
  trialLen_compactPt {C : Ac} {V : C → Type} {I : Type} {X : C}
      (v) (e) (d) (F) (t : PPTrial V I X) (y) (age) :
    (L.compactPt v e).trialLen d F t y age =
      e.trialLen (B.compact v).canSpec d (F.seq (L.horiz false).realize.bundleAF) t
        (fun i => (L.horiz false).realize.g.sub (y i)) age
  trialLen_translate {C : Ac} {V : C → Type} {I : Type} {X : C}
      (x : L.CompactPt) (z : L.Z) (d) (F : AF C L.H.B) (t : PPTrial V I X)
      (y : ∀ {Y}, V Y → Sb (L.H.gen (F Y))) (age : I → ℝ) :
    x.trialLen (z.scale * d) (F.seq (L.D.translate false z).bundleAF) t
        (fun i => (L.D.translate false z).g.sub (y i)) (fun i => z.scale * age i) =
      z.scale * (z • x).trialLen d F t y age
  continuous_trialLen {C : Ac} {V : C → Type} {I : Type} {X : C}
      (F : AF C L.H.B) (t : PPTrial V I X) :
    Continuous fun p : L.CompactPt × ℝ × (∀ Y, V Y → Sb (L.H.gen (F Y))) × (I → ℝ) =>
      p.1.trialLen p.2.1 F t (fun i => p.2.2.1 _ i) p.2.2.2
  trialLen_atTop {C : Ac} {V : C → Type} {X : C} (F : AF C L.H.B) (t : PPTrial V Empty X)
      (y : ∀ {Y}, V Y → Sb (L.H.gen (F Y))) (age : Empty → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ x : L.CompactPt,
      |x.trialLen d F t y age / d - L.genericTrialLen F t y| < ε

section Wire

variable {V : B.R.N → Type} {I : Type} {X : B.R.N}

/-- Window test on wires. -/
def CompactPt.wireTrialLen (x : L.CompactPt) (d : ℝ)
    (t : PPTrial V I X)
    (y : ∀ {Y}, V Y → L.D.sub.sys.pred Y) (age : I → ℝ) : ℝ :=
  x.eval.trialLen (B.compact _).canSpec d B.R.nIncl t (fun i => L.D.sub.incl (y i)) age

end Wire

class WireTrialLaws (L : T.Level) [L.CompactLaws] : Prop where
  wireTrialLen_compactPt {V : B.R.N → Type} {I : Type} {X : B.R.N}
      (v) (e) (d) (t : PPTrial V I X) (y : ∀ {Y}, V Y → L.D.sub.sys.pred Y) (age) :
    (L.compactPt v e).wireTrialLen d t y age =
      e.trialLen (B.compact v).canSpec d B.R.nIncl t (fun i => L.D.sub.incl (y i)) age
  wireTrialLen_translate {V : B.R.N → Type} {I : Type} {X : B.R.N}
      (x : L.CompactPt) (z : L.Z) (d) (t : PPTrial V I X)
      (y : ∀ {Y}, V Y → L.D.sub.sys.pred Y) (age : I → ℝ) :
    x.wireTrialLen (z.scale * d) t (fun i => L.D.action.act z (y i))
        (fun i => z.scale * age i) =
      z.scale * (z • x).wireTrialLen d t y age
  continuous_wireTrialLen {V : B.R.N → Type} {I : Type} {X : B.R.N} (t : PPTrial V I X) :
    Continuous fun p : L.CompactPt × ℝ × (∀ Y, V Y → L.D.sub.sys.pred Y) × (I → ℝ) =>
      p.1.wireTrialLen p.2.1 t (fun i => p.2.2.1 _ i) p.2.2.2
  wireTrialLen_atTop {V : B.R.N → Type} {X : B.R.N} (t : PPTrial V Empty X)
      (y : ∀ {Y}, V Y → L.D.sub.sys.pred Y) (age : Empty → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ x : L.CompactPt,
      |x.wireTrialLen d t y age / d - L.D.sub.sys.len (t.read y Empty.elim)| < ε

namespace CompactPt
export TrialLaws (trialLen_translate)
export WireTrialLaws (wireTrialLen_translate)
end CompactPt

export TrialLaws (trialLen_compactPt continuous_trialLen trialLen_atTop)
export WireTrialLaws (wireTrialLen_compactPt continuous_wireTrialLen wireTrialLen_atTop)

end Tower.Level

class HaveWindow : Prop extends HaveLongWindow where
  trial {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    (L : T.Level) : L.TrialLaws
  wire {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    (L : T.Level) : L.WireTrialLaws

attribute [instance] HaveWindow.trial HaveWindow.wire

end OAI.NumberTheory.Langlands.FundamentalCurve
