module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Paper
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Acoustic
import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Roller.Glide
import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Blow

/-! # Coherence up to a second display -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {A : Ac.{0}} [Tensor A]
    {I D ι : Type} [AddCommGroup D] {M : PIT.Machine I}
    {F : PIT.Folio M D ι} {L : Lab ι} {m : Seal.Mode}
    [Serre.Available.{0}]
    {q : F.Prompt L m A}
    {e : Performance (F.venue L m).C A} {k : q.Cue e.action}
    {T : Test ι} {i : Link q T} {r : Roller i}

public theorem press [SealLaw] [RoofLaw]
    (h : (F.scene L).Acoustic m)
    (u : ∀ a, (F.scene L).Inner m (e.actor a))
    (p : Paper k) (w : r.Ready) (z : Track q) : Pass z r e k := by
  obtain ⟨_,c,s,b⟩ := w.rates
  obtain ⟨d,n⟩ := w.meter z p.plays.good p.gesture
  obtain ⟨θ,l,j⟩ := attest h u (fun a => access (b _ (z.factor a)))
    c (Lab.Access.shows s) d.card
  refine ⟨θ,l,fun x _ g => w.anchor p θ g fun a => ?_⟩
  have a' : θ.move (F.X L m x) a = d.app x a := j x a
  rw [a']
  exact @n x a

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
