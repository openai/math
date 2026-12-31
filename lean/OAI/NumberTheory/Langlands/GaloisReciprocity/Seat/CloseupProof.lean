module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.CloseupAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PeelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Rehearsal.Panes
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Tight.Exact

/-!
# Pane and marginal theorems

Conditional closure of Closeup API from upstream separators.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections

public theorem closeup_proof [RawAPI] [PeelAPI] [Arith.EvalRank] :
    CloseupAPI where
  closeup {R K} _ _ _ {S P} s v := by
    have h : ∀ {p}, p ∈ S.m.retained → S.Rehearsal P p := fun hp =>
      ⟨RawAPI.laws s, hp, PeelAPI.calculus s v, PeelAPI.lcalculus s v hp⟩
    have o : S.PaneLaw :=
      { spec := fun C _ _ _ _ hp hm hw a b => (h hp).pane_exact C a b hw hm
        zoned := fun C _ _ _ hp hw a b _ hx => (h hp).zone_exact C a b hw hx }
    refine ⟨o, fun _ _ _ _ _ _ hp hw _ _ _ => (h hp).cancel hw, ?_⟩
    intro C F x hx peel p j G hp tw w hw a b e tall
    let t : Tight P e C := ⟨h hp, o, F, x, hx, peel⟩
    exact (t.k_eq hw).trans (t.k_exact tw tall)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
