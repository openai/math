module

public import OAI.NumberTheory.Langlands.LatticeModifications.Skyline
public import OAI.NumberTheory.Langlands.PlaceTowerComp

/-!
# Consistency of a tied scope down the path

Used together with `FieldSetup.skyline` (take its scope `l`) when
the splitter is in the placing tower. This last hypothesis matters:
tower cast is a choice on all fields, but restricts compatibly
only in the tower.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith

private theorem eval_cast (B : Base) [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
    (T : PlaceTower) (p : Nat.Primes) (e : (B.prime p).Eval)
    (E : GField) (h : ∃ n, E = T.K n) :
    ∀ x : E, (B.path p e T).emb (E.emb x) =
      T.cast E (p := p) ⟨B.sector p e E, B.p_sector ..⟩ x := by
  obtain ⟨n, rfl⟩ := h
  exact (B.path p e T).emb_emb n

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} [HaveSun]

public theorem Vestibule.path_at_horizon (W : Vestibule S) (hs : ∃ n, S.split = W.P.K n)
    (p : Nat.Primes) (e : (W.B.prime p).Eval) (l : S.Scope p)
    (tie : l.τ = W.P.cast S.split (W.sector p e))
    (x : S.E) :
    (W.B.path p e W.P).emb (S.split.emb x) = l.τ x := by
  rw [tie]
  exact eval_cast W.B W.P p e S.split hs x

end OAI.NumberTheory.Langlands.LatticeModifications
