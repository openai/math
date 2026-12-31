module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Core
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic
import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Scores of displayed arrows
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
variable (X Y : L.Spool)

private theorem encode_iff
    (S : (A D : L.H.Bundle) → Mor A.gen D.gen → Prop)
    (hs : ∀ {A D E f g}, S A D f → S D E g → S A E (f ≫ₐ g))
    (hi : ∀ {A D f}, Bundle.Integral A D f → S A D f)
    (f) :
    S (L.wire X.tag) (L.wire Y.tag) (X.encode Y f) ↔ S X.h Y.h f := by
  have h (X : L.Spool) : S X.h _ X.e.hom ∧ S (L.wire X.tag) X.h X.e.inv :=
    show S X.h (L.wire X.tag) X.e.hom ∧ _ from
    ⟨hi ⟨X.link.hom,rfl⟩,hi ⟨X.link.inv,rfl⟩⟩
  refine ⟨fun w => ?_, fun w => hs (h X).2 (hs w (h Y).1)⟩
  rw [← X.decode_encode Y f]
  exact hs (h X).1 (hs w (h Y).2)

public lemma rat_send' (f) :
    L.WireRat (X.send Y f) ↔ X.h.Rat Y.h f :=
  (L.wireRat_liftArrow _).trans
    (X.encode_iff Y Bundle.Rat Bundle.Rat.seq Bundle.Integral.rat _)

variable [SecondCountableTopology T.K]

public lemma rank_send (f) :
    L.wires.score.rank (X.send Y f) = (len _).rk f := by
  refine (L.liftArrow_rank _).trans ?_
  rw [encode, Length.rk_epic_seq _ X.e.inv_epic, Length.rk_seq_monic _ _ Y.e.hom_monic]

public lemma size_tag : L.wires.size X.tag = X.h.rank := by
  have h := X.rank_send X (aid X.gen)
  rw [X.send_aid, Length.rk_aid] at h
  exact h

public lemma rat_send (f) :
    L.wires.rat (X.send Y f) ↔ X.h.Rat Y.h f := X.rat_send' Y f

variable [L.CoreScores]

public lemma strict_send (f) :
    L.wires.Strict (X.send Y f) ↔ X.h.Strict Y.h f :=
  (L.strict_liftArrow _).trans
    (X.encode_iff Y Bundle.Strict Bundle.Strict.seq Bundle.Integral.strict _)

public lemma clear_send (f) :
    L.wires.score.Clear (X.send Y f) ↔ X.h.Integral Y.h f :=
  (L.clear_liftArrow _).trans
    (X.encode_iff Y Bundle.Integral Bundle.Integral.seq (fun h => h) _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool
