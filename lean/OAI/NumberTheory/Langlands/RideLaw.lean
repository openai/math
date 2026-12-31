module

public import OAI.NumberTheory.Langlands.DG.Graph.Ride
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Cue
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Carriage criterion -/

public section
namespace OAI.NumberTheory.Langlands
open scoped Ac

namespace DG.Graph.Carriage.Rides

variable {A B N C : Ac.{0}} [Tensor A] [Tensor B] [Tensor N]
    {Q : Graph} {r : Q.Carriage B} {v : Q.Trace C}
    {s : ActionA C A} {j : TFun B A} {l : TFun N A} {k : AF N B}

set_option backward.isDefEq.lazyProjDelta false
lemma switch (h : r.Rides v (s.restrict j)) (e : AI l.toAF (k.seq j.toAF)) :
    (r.restrict k).Rides v (s.restrict l) := by
  obtain ⟨i,a,b⟩ := h
  refine ⟨fun x y => ((s.left (v.obj x)).iso (e.app y)).trans (i x (k y)),?_,?_⟩
  · intro x y g n
    have t := a g (k n)
    change s.map _ (j.map (aid (k n))) ≫ₐ _ = _ at t
    change s.map _ (l.map (aid n)) ≫ₐ s.map _ _ ≫ₐ _ =
      (s.map _ _ ≫ₐ _) ≫ₐ v.say (r.edge g (k n))
    rw [AF.map_aid] at t ⊢
    rw [Mor.seq_assoc, ← t, ← raₐ% s.map_seq,← raₐ% s.map_seq]
    simp
  · intro x y z g
    have t := b x (k.map g)
    change s.map _ ((k.seq j.toAF).map g) ≫ₐ _ = _ at t
    change s.map _ (l.map g) ≫ₐ s.map _ (e.app z).hom ≫ₐ _ =
      (s.map _ _ ≫ₐ _) ≫ₐ v.say (r.push x (k.map g))
    rw [Mor.seq_assoc, ← t, ← raₐ% s.map_seq,← raₐ% s.map_seq,e.natural]
    simp

end DG.Graph.Carriage.Rides

namespace LatticeModifications
open PIT

class RideLaw : Prop where
  of_plays : ∀ {I D ι : Type} [AddCommGroup D] {M : Machine I}
    {F : Folio M D ι} {L : Lab ι} {b : ℕ} {m : Seal.Mode}
    [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
    {q : F.Prompt L m A} {s} {c : q.Cue s},
    F.studio.Valid L b → (t : c.Plays) →
      t.op.carriage.Rides (F.gen L m).trace (s.restrict q.c.via)

end LatticeModifications
end OAI.NumberTheory.Langlands
