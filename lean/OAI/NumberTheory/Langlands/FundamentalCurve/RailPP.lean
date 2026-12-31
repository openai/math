module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Carriage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trial

/-! Descendant PP windows. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith WireClass

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    (W : WireClass B.R) (U : B.R.wires.Sub)

local notation "J" => W.journal U

namespace WireClass

def pp {C : Ac} {V : C → Type} {I : Type} {X : C}
    (v : Option Nat.Primes) (x : W.spec U) (d : ℝ)
    (F : AF C (J).R.B) (t : PPTrial V I X)
    (y : ∀ {Y}, V Y → Sb ((J).R.gen (F Y))) (age : I → ℝ) : ℝ :=
  (W.view U v x).trialLen (B.compact v).canSpec d (F.seq (J).realize.bundleAF) t
    (fun j => (J).realize.g.sub (y j)) age

def wirePP {V : W.N → Type} {I : Type} {X : W.N}
    (v : Option Nat.Primes) (x : W.spec U) (d : ℝ)
    (t : PPTrial V I X)
    (y : ∀ {Y}, V Y → Sb (B.R.gen (W.incl Y))) (age : I → ℝ) : ℝ :=
  (W.view U v x).trialLen (B.compact v).canSpec d W.incl.toAF t y age

end WireClass

namespace Carriage

variable {W U} (D : Carriage T W U)

structure Trials : Prop where
  evaluate {C : Ac} {V : C → Type} {I : Type} {X : C}
      (v e d F) (t : PPTrial V I X) (y age) :
    W.pp U v (W.entry U v e) d F t y age =
      e.trialLen (B.compact v).canSpec d (F.seq (J).realize.bundleAF) t
        (fun j => (J).realize.g.sub (y j)) age
  scale {C : Ac} {V : C → Type} {I : Type} {X : C}
      {v x} (hx : x ∈ W.locus U v)
      {z i} (h : W.Rolls T U z i) (d) (F : AF C (J).R.B) (t : PPTrial V I X)
      (y : ∀ {Y}, V Y → Sb ((J).R.gen (F Y))) (age : I → ℝ) :
    W.pp U v x (z.scale*d) (F.seq i.bundleAF) t
        (fun j => i.g.sub (y j)) (fun j => z.scale * age j) =
      z.scale * W.pp U v (D.act z x) d F t y age
  cont {C : Ac} {V : C → Type} {I : Type} {X : C}
      (v) (F : AF C (J).R.B) (t : PPTrial V I X) :
    Continuous fun p : (W.locus U v) × ℝ × (∀ Y, V Y → Sb ((J).R.gen (F Y))) × (I → ℝ) =>
      W.pp U v p.1 p.2.1 F t (fun j => p.2.2.1 _ j) p.2.2.2
  wire_eval {V : W.N → Type} {I : Type} {X : W.N}
      (v e d) (t : PPTrial V I X)
      (y : ∀ {Y}, V Y → (W.restrict U).sys.pred Y) (age) :
    W.wirePP U v (W.entry U v e) d t (fun j => (y j).val) age =
      e.trialLen (B.compact v).canSpec d W.incl.toAF t (fun j => (y j).val) age
  wire_scale {V : W.N → Type} {I : Type} {X : W.N}
      {v x} (hx : x ∈ W.locus U v) {z} (hz : W.Available T U z)
      (d) (t : PPTrial V I X)
      (y : ∀ {Y}, V Y → (W.restrict U).sys.pred Y) (age : I → ℝ) :
    W.wirePP U v x (z.scale*d) t
        (fun {Y} j => T.D.eval z (X := W.toN Y) (y j).val) (fun j => z.scale * age j) =
      z.scale * W.wirePP U v (D.act z x) d t (fun j => (y j).val) age
  wire_cont {V : W.N → Type} {I : Type} {X : W.N}
      (v) (t : PPTrial V I X) :
    Continuous fun p : (W.locus U v) × ℝ × (∀ Y, V Y → (W.restrict U).sys.pred Y) × (I → ℝ) =>
      W.wirePP U v p.1 p.2.1 t (fun j => (p.2.2.1 _ j).val) p.2.2.2

end Carriage
end OAI.NumberTheory.Langlands.FundamentalCurve
