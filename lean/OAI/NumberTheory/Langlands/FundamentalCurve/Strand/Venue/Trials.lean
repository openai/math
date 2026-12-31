module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Red
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked

/-! Window tests on one axis. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

namespace Venue

variable (D : Venue L)

section Bundle

variable {C : Ac} {V : C → Type} {I : Type} {X : C}

/-- Window test based on horizontal bundles. -/
def trialLen (x : L.Pt) (d : ℝ)
    (F : AF C L.H.B) (t : PPTrial V I X)
    (y : ∀ {Y}, V Y → Sb (L.H.gen (F Y))) (age : I → ℝ) : ℝ :=
  (D.eye x).trialLen (D.spot _).canSpec d (F.seq (L.horiz false).realize.bundleAF) t
    (fun i => (L.horiz false).realize.g.sub (y i)) age

end Bundle

structure TrialLaws : Prop where
  trialLen_read {C : Ac} {V : C → Type} {I : Type} {X : C}
      {v} (h : Cell v) (e) (d) (F) (t : PPTrial V I X) (y) (age) :
    D.trialLen (D.inlet v e) d F t y age =
      e.trialLen (D.spot v).canSpec d (F.seq (L.horiz false).realize.bundleAF) t
        (fun i => (L.horiz false).realize.g.sub (y i)) age
  trialLen_translate {C : Ac} {V : C → Type} {I : Type} {X : C}
      (x : L.Pt) (z : L.Z) (d) (F : AF C L.H.B) (t : PPTrial V I X)
      (y : ∀ {Y}, V Y → Sb (L.H.gen (F Y))) (age : I → ℝ) :
    D.trialLen x (z.scale * d) (F.seq (L.D.translate false z).bundleAF) t
        (fun i => (L.D.translate false z).g.sub (y i)) (fun i => z.scale * age i) =
      z.scale * D.trialLen (z • x) d F t y age
  continuous_trialLen {C : Ac} {V : C → Type} {I : Type} {X : C}
      (F : AF C L.H.B) (t : PPTrial V I X) :
    Continuous fun p : L.Pt × ℝ × (∀ Y, V Y → Sb (L.H.gen (F Y))) × (I → ℝ) =>
      D.trialLen p.1 p.2.1 F t (fun i => p.2.2.1 _ i) p.2.2.2

section Wire

variable {V : B.R.N → Type} {I : Type} {X : B.R.N}

/-- Window test on wires. -/
def wireTrialLen (x : L.Pt) (d : ℝ)
    (t : PPTrial V I X)
    (y : ∀ {Y}, V Y → L.D.sub.sys.pred Y) (age : I → ℝ) : ℝ :=
  (D.eye x).trialLen (D.spot _).canSpec d B.R.nIncl t (fun i => L.D.sub.incl (y i)) age

end Wire

structure WireTrialLaws : Prop where
  wireTrialLen_read {V : B.R.N → Type} {I : Type} {X : B.R.N}
      {v} (h : Cell v) (e) (d) (t : PPTrial V I X) (y : ∀ {Y}, V Y → L.D.sub.sys.pred Y) (age) :
    D.wireTrialLen (D.inlet v e) d t y age =
      e.trialLen (D.spot v).canSpec d B.R.nIncl t (fun i => L.D.sub.incl (y i)) age
  wireTrialLen_translate {V : B.R.N → Type} {I : Type} {X : B.R.N}
      (x : L.Pt) (z : L.Z) (d) (t : PPTrial V I X)
      (y : ∀ {Y}, V Y → L.D.sub.sys.pred Y) (age : I → ℝ) :
    D.wireTrialLen x (z.scale * d) t (fun i => L.D.action.act z (y i))
        (fun i => z.scale * age i) =
      z.scale * D.wireTrialLen (z • x) d t y age
  continuous_wireTrialLen {V : B.R.N → Type} {I : Type} {X : B.R.N} (t : PPTrial V I X) :
    Continuous fun p : L.Pt × ℝ × (∀ Y, V Y → L.D.sub.sys.pred Y) × (I → ℝ) =>
      D.wireTrialLen p.1 p.2.1 t (fun i => p.2.2.1 _ i) p.2.2.2

end Venue

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
