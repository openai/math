module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Descend
import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Mute

/-! # Changing the listening functor -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Plays

open _root_.CategoryTheory
open scoped Ac

variable {G : DG.Graph} {T : Type} [Category* T]
  {C D N : Ac.{0}} [Abel D] [Tensor N] {V : Roll G T C}
  {F H : AF C D} {r : G.Carriage N} {s : Radio D N}

theorem tune (h : Plays (hear V F) V.live r s) (e : AI F H) :
    Nonempty (Plays (hear V H) V.live r s) := by
  let q (X : C) := Sq.epi _ (e.app X).hom_epic
  have natural {X Y} (f : Mor X Y) : (q X).Square (q Y) (F.map f) (H.map f) := by
    intro x y i
    rw [Sq.epi_has, ← Mor.seq_apply, e.natural, Mor.seq_apply, Sq.epi_has.mp i]
  refine h.mute ⟨fun _ _ _ => q _, fun _ {_ _} _ _ _ => natural _, fun _ _ _ _ => natural _⟩ ?_
  intro x a p u v
  simp [q, hear, Sq.epi_lo, Sq.epi_hi, Mor.push_top,
    (e.app _).hom_monic.ker]
  exact (h.go x a p u v).hom_epic.range

end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Plays
