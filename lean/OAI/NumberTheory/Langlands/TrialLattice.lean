module

public import OAI.NumberTheory.Langlands.SplitLattice
public import OAI.NumberTheory.Langlands.ObsDefs
public import OAI.NumberTheory.Langlands.Trial
public import OAI.NumberTheory.Langlands.PP.Mark
import OAI.NumberTheory.Langlands.ObsBasic

/-!
# Observed trials reduce to lattice trials

After a split injection (hence in particular for predicate length), a trial
can be computed on a single wire as a lattice expression in

* the observations on that wire of zero, images of top along split injections,
  images of the cut inputs along split injections;
* the marks themselves on that wire.

This unsorted syntax is useful for length formulas.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
universe u v w

variable {C : Ac.{u}} {X Y : C}

theorem PPSplit.map_mark (j : PPSplit X Y) {S : PP C} (m : S.Mark) :
    S.map j.f (m X) = S.map j.f ⊤ ⊓ m Y := by
  have h : m X = S.pre j.f (m Y) := by
    refine le_antisymm (S.map_le_iff.mp (m.stable j.f)) ?_
    calc
      _ ≤ S.pre j.f (S.pre j.r (m X)) := S.pre_mono _ (S.map_le_iff.mp (m.stable j.r))
      _ = _ := by rw [← S.pre_seq, j.eq, S.pre_aid]
  rw [h, S.map_pre]

theorem PPSplit.length {G : Type} [AddCommGroup G] {S : PP C}
    (j : PPSplit X Y) (L : S.Length G) (x) :
    L (S.map j.f x) = L x := by
  have h := L.add j.f x
  rw [j.pre_bot, inf_bot_eq, L.bot, zero_add] at h
  exact h.symm

namespace PPTerm

open Combinatorics.Langlands

variable {V : C → Type v} {I : Type w}

private def Tile.simple :
    Tile (fun Y => V Y ⊕ I) X → LatExpr (Tile V X ⊕ I)
  | .bot => .leaf (.inl .bot)
  | .top j => .leaf (.inl (.top j))
  | .var j (.inl x) => .leaf (.inl (.var j x))
  | .var j (.inr i) => .inf (.leaf (.inl (.top j))) (.leaf (.inr i))

private theorem Tile.simple_eval (b : Tile (fun Y => V Y ⊕ I) X)
    {S T : PP C} (a : SpMap S.toRawPP T.toRawPP)
    (x : ∀ {Y}, V Y → S.pred Y) (m : I → T.Mark) :
    b.simple.eval (Sum.elim (fun u => a.sp (Tile.atVar x u)) (fun i => m i X)) =
      b.atVar (fun {_} => Sum.elim (fun k => a.sp (x k)) (fun i => m i _)) := by
  match b with
  | .bot => exact a.sp_bot
  | .top j =>
    change a.sp (S.map j.f ⊤) = T.map j.f ⊤
    rw [a.sp_map_of_split _ _ j.eq, a.sp_top]
  | .var j (.inl k) => exact a.sp_map_of_split _ _ j.eq _
  | .var j (.inr i) =>
    change a.sp (S.map j.f ⊤) ⊓ m i X = T.map j.f (m i _)
    rw [a.sp_map_of_split _ _ j.eq, a.sp_top, j.map_mark]

/-- Reduction from a trial to a lattice expression on one wire.
`Tile.atVar x` maps tiles to predicates: zero, images of top and
images of cuts of the assignment along split injections.
-/
theorem exists_trial_lattice (t : PPTrial V I X) :
    ∃ (Y : C) (j : PPSplit X Y) (e : LatExpr (Tile V Y ⊕ I)),
      ∀ {S T : PP C} (a : SpMap S.toRawPP T.toRawPP)
        (x : ∀ {Z}, V Z → S.pred Z) (m : I → T.Mark),
        T.map j.f (t.read (fun k => a.sp (x k)) (fun i => m i _)) =
        e.eval (Sum.elim (fun u => a.sp (Tile.atVar x u)) (fun i => m i Y)) := by
  obtain ⟨Y,j,e,h⟩ := t.exists_tiles
  refine ⟨Y, j, e.eval Tile.simple, ?_⟩
  intro S T a x m
  rw [read, ← h T, LatExpr.eval_eval]
  exact congrArg _ (funext fun u => (u.simple_eval a x m).symm)

end PPTerm
end OAI.NumberTheory.Langlands
