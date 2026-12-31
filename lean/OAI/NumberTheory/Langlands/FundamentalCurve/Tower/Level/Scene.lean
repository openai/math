module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Edge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Air

/-!
# Slot and tape evaluations yielding slates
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
@[expose] public section

/-- Tape and other slot (the cap), both pencil families on an upper domain D,
and posed slot family, full-width. The cap evaluation surjects on D. -/
structure Scene (d : Type) [Fintype d] (X : L.Spool) where
  air : Air d X
  tape : Diagram d L.H.B
  cap : Diagram d L.H.B
  fix (W) : Mor (tape W) (cap W)
  varEval (z W) : Mor (tape W) (air.slot z W)

namespace Scene

variable (s : Scene d X) (D : Set (Width d))

structure Good : Prop where
  upper : Upper D
  air : s.air.Good
  tape : IsPencil L.hScalar.target D s.tape
  cap : IsPencil L.hScalar.target D s.cap
  epi W : W ∈ D → (L.H.obj.map (s.fix W)).Epic
  fix : s.tape.Natural s.cap D s.fix
  varEval z : s.tape.Natural (s.air.slot z) D (s.varEval z)

open Classical in
def base : Diagram d L.H.B where
  obj W := edge (s.fix W)
  map {W V} a := Classical.epsilon
    (fun x => enter (s.fix W) ≫ₐ s.tape.map a = x ≫ₐ enter (s.fix V))

def slate : Slate d X :=
  ⟨s.air,s.base,fun W z => enter (s.fix W) ≫ₐ s.varEval z W⟩

abbrev page (W) := s.slate.page W

/-- Rank and loss bounds in terms of slot and tape families. -/
structure Audit (W) (S : Set L.Z) (c : L.Z → ℝ) (δ : ℝ) : Prop where
  rank : brank (s.tape W) = X.h.rank + brank (s.cap W)
  cost (z) : z ∉ S →
    bdeg (s.air.slot z W) + bdeg (s.cap W) - bdeg (s.tape W) - c z ≤
      (δ * (z.scale+1)) * X.h.rank

variable {s D}

lemma Good.slate (h : s.Good D) : s.slate.Good D := by
  refine ⟨h.air, fun {W V} w v a z => ?_⟩
  have e : enter (s.fix W) ≫ₐ s.tape.map a = s.base.map a ≫ₐ enter (s.fix V) :=
    Classical.epsilon_spec ((wing_enter _).liftSq (wing_enter _) (h.fix w v a).symm)
  change (enter (s.fix W) ≫ₐ s.varEval z W) ≫ₐ (s.air.slot z).map a = _
  rw [Mor.seq_assoc,← h.varEval z w v a, ← Mor.seq_assoc, e]
  exact Mor.seq_assoc ..

lemma Good.budget (h : s.Good D) {W} (hw : W ∈ D) {S c δ} (k : s.Audit W S c δ) :
    (s.page W).Budget S c δ := by
  obtain ⟨r,e⟩ := (wing_enter _).equations (h.epi W hw)
  refine ⟨add_right_cancel (r.symm.trans k.rank), fun z hz => ?_⟩
  have q := k.cost z hz
  rw [e, add_sub_add_right_eq_sub] at q
  exact q

end Scene

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
